#!/usr/bin/env python3
"""La COUCHE D'ANALYSE et de RENDU du grand tapis des portages Rust (#32251).

(#26364, tranche T7 -- dette technique des organes)

« rust_tapis.py » rend la table de tapis des portages Rust à prévoir : une
ligne par jumeau Rust à créer, avec la station, la série, la page, le carnet
Python source, le jumeau C#, l'état de la spec, l'amorce exécutée, le
spécifieur, le codeur, le claim et la PR avec son état. Ce module porte la
PART QUI DÉCIDE de cette couche : il reçoit du TEXTE ou des STRUCTURES déjà
lues et rend des STRUCTURES.

Le module est PUR : ni lecture de fichier, ni appel réseau, ni écriture, ni
code de sortie, ni lecture de l'horloge, ni journalisation, ni « print ». Il
n'importe jamais l'organe -- la flèche est à sens unique. Son contrat de
pureté est vérifié sur son ARBRE SYNTAXTIQUE par
« scripts/coordination/tests/test_rust_tapis_analyse.py ».

Restent dans l'organe les lectures et mesures : « _fichiers_tracked » (git),
« _gh » / « _api » / « _issues_du_chemin » / « _commentaires » /
« _prs_ouvertes » / « _fichiers_pr » (réseau), « _parse_claims » (lecteur
officiel importé), « _charger_cache » / « _ecrire_cache » (disque et
horloge), « prs_par_fichier » (lit les fichiers de chaque PR), « collecter »
(lectures + cache), « corps_station » et « corps_hors_chemin » (horloge),
« publier » / « _upsert » (écriture) et « main » (arguments, sortie). L'organe
MESURE, ce module DÉCIDE.

Aucune décision n'est dupliquée : l'organe importe les noms de ce module et
les expose dans son propre espace de noms.
"""
from __future__ import annotations

import datetime
import fnmatch
import re
from dataclasses import dataclass, field, fields
from pathlib import Path

#: Racine des carnets dans l'arbre du dépôt.
RACINE_NOTEBOOKS = "MyIA.AI.Notebooks/"

#: Le chemin des stations (#26510, commentaire 7727130907, 15/12).
#: `series` : préfixes de chemin (relatifs à `MyIA.AI.Notebooks/`) nommés au
#: tracé pour la station. Une page dont la série n'est pas nommée ici n'est
#: pas classée : elle ressort en `hors chemin`.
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
            "SymbolicAI/SolveursSMT",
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

#: L'issue de qualification des bibliotheques (#32250) : tant qu'elle n'est
#: pas close, les colonnes de contenu valent `a qualifier`.
ISSUE_QUALIFICATION = 32250

#: Age au-dela duquel un claim sans PR est perime (protocole de claim).
SEUIL_PEREMPTION_H = 48

#: Marqueur du commentaire de synthese.
MARQUEUR_SYNTHESE = "<!-- RUST-TAPIS:SYNTHESE:START -->"
FIN_SYNTHESE = "<!-- RUST-TAPIS:SYNTHESE:END -->"

#: Valeur des colonnes de contenu tant que #32250 n'a pas livre.
A_QUALIFIER = "a qualifier"

_ISO = "%Y-%m-%dT%H:%M:%SZ"

#: Les titres d'issue qui portent une page du chemin Rust.
_TITRE_PAGE = re.compile(
    r"^(Spec portage Rust|Parite Rust)\s*[-:]\s*(?P<page>.+?)"
    r"(\s*\((?P<lot>[^)]*)\))?\s*$"
)

#: Les titres d'issue qui portent un lot.
_TITRE_LOT = re.compile(r"^\[Origami Rust\]\s*Lot\s*.?Rust std\s*·\s*(?P<lot>.+?)\s*$")

#: Les titres d'issue qui portent une station du chemin.
_TITRE_STATION = re.compile(r"^\[Chemin Rust · Station (?P<numero>\d+)\]")

#: Prefixe des titres d'issue de la campagne Origami Rust, toutes variantes.
#: Le prefixe seul suffit a dire que l'issue **porte des claims de pages** :
#: les lots nomment « Rust std » (#35254 ...) ou « Rust · vllm n°47 »
#: (#36458, #36499), et le grand tapis lui-meme est « [Origami Rust · Pli 2
#: bis] » (#32251). Un filtre trop etroit **ignorait ces issues** : leurs
#: commentaires n'etaient jamais lus, donc leurs claims etaient invisibles et
#: leurs pages portees semblaient « sans claim actif » — un signal faux.
_PREFIXE_ORIGAMI = re.compile(r"^\[Origami Rust[^\]]*\]")


def est_issue_du_chemin(titre: str) -> bool:
    """L'issue porte-t-elle des claims de pages du chemin Rust ?

    Quatre familles sont acceptees : station, lot, spec de page, et le prefixe
    « [Origami Rust … ] » qui couvre **toutes** les variantes de titre de la
    campagne (lots « Rust std », lots « Rust · vllm n°47 », et le grand tapis
    « Pli 2 bis »).
    """
    if not titre:
        return False
    if _TITRE_STATION.match(titre) or _TITRE_LOT.match(titre) or _TITRE_PAGE.match(titre):
        return True
    return bool(_PREFIXE_ORIGAMI.match(titre))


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
    pr_ref: int | None = None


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
# Les claims
# --------------------------------------------------------------------------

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


def claims_actifs(claims: list[Claim],
                  pr_states: dict[int, str] | None = None) -> dict[str, Claim]:
    """Le dernier claim **actif** par lane, sous la semantique **v2**.

    Le reducteur est celui du protocole : `[CLAIMED]` et `[CLAIMED-AMEND]`
    ouvrent, les autres marqueurs ferment. Un lane sans `lane` lisible est
    signale comme `(non attribuee)` : elle n'est jamais devinee.

    **Un `[DELIVERED]` dont la PR est encore ouverte ne libere pas la lane**
    (#12386, semantique v2 du protocole de claim) : la substance est en vol,
    la page reste occupee jusqu'a la fusion de la PR. Avant ce correctif, la
    livraison d'une page fermait le verrou de la lane **et** faisait passer
    les autres pages du meme lot en « portee sans claim » — un signal
    **faux**, mesure a 12 pages de la campagne.

    `pr_states` est injecte (le module reste pur) : `{numero_de_pr: "OPEN" |
    "MERGED" | "CLOSED"}`. Une PR absente de la carte vaut PR **fermee** : le
    verrou est libere, l'absence d'information ne bloque personne.
    """
    actifs: dict[str, Claim] = {}
    for claim in sorted(claims, key=lambda c: (c.created_at, c.issue)):
        if claim.action == "open":
            actifs[claim.lane] = claim
        elif claim.marker == "DELIVERED" and claim.pr_ref is not None:
            etat = (pr_states or {}).get(claim.pr_ref)
            if etat in ("OPEN", "MERGED"):
                # La PR est en vol (ou fusionnee) : la lane reste bloquee sur
                # le perimetre livre.
                actifs[claim.lane] = claim
            elif claim.lane in actifs:
                del actifs[claim.lane]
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
# L'etat d'une page
# --------------------------------------------------------------------------

def _mots(texte: str) -> frozenset[str]:
    """Les mots significatifs d'un nom de page (minuscules, sans ponctuation)."""
    return frozenset(
        mot for mot in re.split(r"[^0-9A-Za-z]+", texte.lower()) if mot
    )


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


# --------------------------------------------------------------------------
# Les signaux et la reconstruction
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


#: Les champs connus des structures relues d'un cache.
_CHAMPS_PAGE = frozenset(f.name for f in fields(Page))
_CHAMPS_CLAIM = frozenset(f.name for f in fields(Claim))


def _page_de(donnees: dict) -> Page:
    """Une page relue d'un cache : un champ inconnu est ignore.

    Le cache de transport peut avoir ete ecrit par une version qui ne
    connait pas tous les champs (ou qui en connait un de plus) : une
    difference de forme doit **degrader** l'organe, pas le planter.
    """
    return Page(**{k: v for k, v in donnees.items() if k in _CHAMPS_PAGE})


def _claim_de(donnees: dict) -> Claim:
    """Un claim relu d'un cache : un champ inconnu est ignore.

    Memes raisons que `_page_de` : le champ `pr_ref` ajoute apres coup
    faisait planter l'organe sur un cache ecrit par une autre version.
    """
    return Claim(**{k: v for k, v in donnees.items() if k in _CHAMPS_CLAIM})


def _reconstruire(donnees: dict) -> tuple[list[Page], list[dict], list[Claim],
                                          dict[str, list[dict]]]:
    pages = [_page_de(p) for p in donnees["pages"]]
    issues = donnees["issues"]
    claims = [_claim_de(c) for c in donnees["claims"]]
    prs_index = donnees["prs_index"]
    return pages, issues, claims, prs_index


def prs_rust(prs: list[dict]) -> list[dict]:
    """Le criblage : les PRs qui portent `Rust` dans leur titre ou leur branche.

    Mesure : les PRs `Add(notebooks,#N): X-Rust -- portage depuis X-Python`.
    Les seules PRs dont on lit la liste de fichiers sont celles-la -- une PR
    sans mention de Rust ne peut pas creer de jumeau Rust. La lecture des
    fichiers reste dans l'organe (reseau) ; le criblage est ici.
    """
    retenues: list[dict] = []
    for pr in prs:
        titre = (pr.get("title") or "").lower()
        branche = ((pr.get("head") or {}).get("ref") or "").lower()
        if "rust" in titre or "rust" in branche:
            retenues.append(pr)
    return retenues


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
