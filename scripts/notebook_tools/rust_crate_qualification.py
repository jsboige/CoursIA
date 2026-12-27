#!/usr/bin/env python3
"""Qualifie des projets Rust en vue d'une adoption dans la suite Rust du cluster.

Ce que cet outil qualifie -- et ce qu'il ne qualifie pas
---------------------------------------------------------
Il mesure, **sans jamais executer ni integrer** le code des projets qualifies :

- la surface de distribution : crates publiees sur crates.io, versions, telechargements ;
- l'identite de licence : texte du fichier LICENSE du depot, empreinte SHA-256, et
  presence d'une clause de restriction (un « rider ») ;
- la maturite : activite du depot, versions publiees, forme du manifeste racine ;
- la demande du cluster : nombre de carnets du corpus qui importent la famille Python
  correspondante -- organe natif `rust_ecosystem_census.py`, reutilise tel quel.

Ce qu'il ne qualifie **pas** : l'API reellement exposee, et le comportement a
l'execution. La lecture du code source d'un projet qualifie et son execution
dependent des droits que sa licence accorde aux acteurs automatises : c'est une
question de droits, pas une limite technique, et elle se mesure sur le texte
de la licence. Le temoin d'execution, lui, a son propre outil
(`scripts/notebook_tools/franken_witness/`).

La porte de droits des projets Franken est **levee depuis le 2026-12-21** par
la decision du mainteneur (question Z27 ; reponse relevee sur son registre
vivant le 21/12 a 17:29Z, relayee par le coordinateur `myia-ai-01:CoursIA` le
21/12, message RooSync `ai01-c0394-ans-z27-ai01c2`) : le rider
OpenAI/Anthropic n'exclut pas les acteurs de la flotte. L'option
`--rider-bloquant` rejoue la lecture stricte d'avant cette decision.

Sorties : tableau markdown (`--markdown`), JSON (`--json`).

Usage :

    python scripts/notebook_tools/rust_crate_qualification.py \\
        --projets Dicklesworthstone/franken_numpy=numpy,Dicklesworthstone/frankensearch=ortools

Le jeton GitHub est lu dans l'environnement (`GH_TOKEN`) ; aucun jeton n'est ecrit
dans le code ni dans la sortie.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import sys
import urllib.error
import urllib.request
from urllib.parse import quote, urlsplit
from collections import Counter
from dataclasses import asdict, dataclass, field
from typing import Any, Callable

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

CRATES_IO = "https://crates.io/api/v1/crates"
GITHUB_API = "https://api.github.com"
#: Hotes compares EXACTEMENT, jamais par sous-chaine : une URL qui porte
#: ``api.github.com`` dans son chemin ou sa query n'est pas l'API GitHub.
HOTE_GITHUB = "api.github.com"
HOTE_CRATES_IO = "crates.io"
USER_AGENT = "CoursIA-rust-crate-qualification (repos jsboige/CoursIA)"

#: Familles Python dont la demande est mesuree par le recensement du corpus.
FAMILLES = ("numpy", "pandas", "scipy", "torch", "sklearn", "ortools", "sympy")

#: Porte de droits des projets Franken : levee par la decision du mainteneur du
#: 2026-12-21 (question Z27 ; reponse relevee sur son registre vivant le
#: 21/12 a 17:29Z, relayee par le coordinateur `myia-ai-01:CoursIA` le 21/12,
#: message RooSync `ai01-c0394-ans-z27-ai01c2`) : le rider OpenAI/Anthropic
#: n'exclut pas les acteurs de la flotte. Ce n'est pas une appreciation de
#: l'outil, c'est une decision datee et tracable ; `--rider-bloquant` rejoue
#: la lecture stricte.
PORTE_RIDER_LEVEE = True


@dataclass
class Projet:
    """Un projet a qualifier : son depot et la famille Python qui en tient lieu."""

    depot: str
    famille: str


@dataclass
class Mesure:
    """Tout ce qui est mesure sur un projet -- aucune valeur supposee."""

    projet: str
    famille: str
    pousse_le: str = ""
    etoiles: int = 0
    issues_ouvertes: int = 0
    licence_spdx_github: str = ""
    licence_sha256: str = ""
    est_mit: bool = False
    rider: bool = False
    rider_bloque_acteurs_ia: bool = False
    clauses: list[str] = field(default_factory=list)
    membres_workspace: int = 0
    membres: list[str] = field(default_factory=list)
    manifeste_paquet: bool = False
    crates_publiees: list[dict[str, Any]] = field(default_factory=list)
    licences_crates_io: list[str] = field(default_factory=list)
    demande_carnets: int = 0
    verdict: str = ""
    motif: str = ""


# --------------------------------------------------------------------------- IO


def _hote(url: str) -> str:
    """Hote d'une URL, compare exactement (jamais par sous-chaine).

    ``"api.github.com" in url`` est vrai pour ``https://api.github.com.evil/``
    comme pour ``https://evil/?api.github.com`` : le jeton partirait alors vers
    un hote qui n'est pas GitHub. On compare donc l'hote PARSE.
    """
    try:
        return (urlsplit(url).hostname or "").lower()
    except ValueError:
        return ""


def _http(url: str, entetes: dict[str, str] | None = None) -> bytes:
    """Recupere une URL. Le jeton GitHub vient de l'environnement, jamais du code."""
    entetes = dict(entetes or {})
    entetes.setdefault("User-Agent", USER_AGENT)
    jeton = os.environ.get("GH_TOKEN")
    if jeton and _hote(url) == HOTE_GITHUB:
        entetes.setdefault("Authorization", f"Bearer {jeton}")
    requete = urllib.request.Request(url, headers=entetes)
    with urllib.request.urlopen(requete, timeout=30) as reponse:  # noqa: S310
        return reponse.read()


def http_json(url: str) -> dict[str, Any]:
    """Retourne la charge JSON d'une URL ; une charge vide si l'URL repond 404."""
    try:
        return json.loads(_http(url).decode("utf-8"))
    except urllib.error.HTTPError as erreur:
        if erreur.code == 404:
            return {}
        raise


def http_texte(url: str) -> str:
    """Retourne le texte d'une URL ; une chaine vide si l'URL repond 404."""
    try:
        return _http(url).decode("utf-8", errors="replace")
    except urllib.error.HTTPError as erreur:
        if erreur.code == 404:
            return ""
        raise


def contenu_github(depot: str, chemin: str, sha: str) -> str:
    """Retourne le contenu d'un fichier du depot, decode en base64 par l'API."""
    charge = http_json(f"{GITHUB_API}/repos/{depot}/contents/{chemin}?ref={sha}")
    if "content" not in charge:
        return ""
    return base64.b64decode(charge["content"]).decode("utf-8", errors="replace")


# ------------------------------------------------------------------ fonctions pures


def detecter_rider(texte: str) -> dict[str, Any]:
    """Relit un texte de licence et rend ce qu'il dit, sans l'interpreter.

    On cherche une clause de restriction additionnelle : un « rider » qui retire
    des droits a certaines parties et interdit de leur fournir le logiciel. Le
    verdict retient deux faits mesurables : la restriction existe-t-elle, et
    mentionne-t-elle les agents (donc les acteurs automatises) ?

    La recherche ignore la mise en page : un texte de licence coupe ses phrases
    sur plusieurs lignes, et une recherche litterale de la clause raterait alors
    un texte qui la contient. On normalise donc les espaces avant de chercher.

    Les clauses citees sont des extraits courts, pour la preuve.
    """
    plat = " ".join(texte.split())
    minuscule = plat.lower()
    mit = "permission is hereby granted" in minuscule
    restreint = "no rights are granted" in minuscule
    parties = "restricted part" in minuscule
    rider = ("rider" in minuscule) or (restreint and parties)
    actors = "agent" in minuscule
    clauses: list[str] = []
    for motif in (
        "no rights are granted to any Restricted Party",
        "Restricted Parties\" means",
        "this rider controls",
    ):
        position = minuscule.find(motif.lower())
        if position >= 0:
            clauses.append(plat[position:position + 160].strip())
    return {
        "est_mit": mit,
        "rider": rider and restreint,
        "bloque_acteurs_ia": rider and restreint and actors,
        "clauses": clauses,
    }


def decider(mesure: Mesure, porte_rider_levee: bool = PORTE_RIDER_LEVEE) -> tuple[str, str]:
    """Rend le verdict motive d'un projet : (verdict, motif).

    Les verdicts possibles :

    - ``REPORT``  : adoption reportee -- la licence n'est pas etablie pour les
      acteurs automatises, ou le projet n'est pas distribue ;
    - ``RETESTER`` : les deux conditions sont reunies, la qualification fine
      (temoin, temoin negatif) reste a produire au pli suivant ;
    - ``ECARTER`` : aucun interet pour le corpus du cluster.

    Le verdict ne depend que de faits mesures : pas dappreciation. La seule
    entree qui ne soit pas une mesure du depot est la porte de droits, une
    decision datee du mainteneur (``PORTE_RIDER_LEVEE``), que
    ``porte_rider_levee=False`` rejoue en lecture stricte.
    """
    if mesure.rider_bloque_acteurs_ia and not porte_rider_levee:
        return (
            "REPORT",
            "droits non etablis pour les acteurs automatises : clause de restriction "
            "dans le LICENSE du depot ; le temoin reste reserve au maintienien humain, "
            "une autorisation ecrite de l'auteur est requise",
        )
    if not mesure.est_mit:
        return (
            "REPORT",
            "licence non identifiee comme MIT : qualification de droits a faire",
        )
    if not mesure.crates_publiees:
        return (
            "REPORT",
            "aucun crate publie sur crates.io : adoption par dependance git, cout "
            "pedagogique eleve et surface non verifiee",
        )
    if mesure.rider:
        return (
            "RETESTER",
            "MIT + rider, porte de droits levee par la decision du mainteneur du 2026-12-21 "
            "(Z27) : la clause accompagne toute redistribution, avec une ligne dans "
            "THIRD_PARTY_NOTICES.md ; temoin et temoin negatif a produire",
        )
    return ("RETESTER", "licence standard et distribution presente : temoin et temoin negatif a produire")


def tableau(mesures: list[Mesure]) -> str:
    """Rend le tableau markdown de qualification."""
    entetes = (
        "| projet | famille | demande | crates publiees | licence | rider | "
        "activite | verdict |\n|---|---|---:|---:|---|---|---|---|"
    )
    lignes = []
    for mesure in mesures:
        licence = "MIT + rider" if mesure.rider else ("MIT" if mesure.est_mit else "inconnue")
        crates = ", ".join(c["nom"] for c in mesure.crates_publiees[:3]) or "aucune"
        if len(mesure.crates_publiees) > 3:
            crates += f" (+{len(mesure.crates_publiees) - 3})"
        lignes.append(
            f"| `{mesure.projet}` | {mesure.famille} | {mesure.demande_carnets} | "
            f"{crates} | {licence} | {'oui' if mesure.rider else 'non'} | "
            f"{mesure.pousse_le[:10]} | {mesure.verdict} |"
        )
    return "\n".join([entetes, *lignes])


# ------------------------------------------------------------------ mesures


def demander_crates(prefixes: set[str]) -> dict[str, dict[str, Any]]:
    """Interroge crates.io et rend, par prefixe, les crates qui le portent.

    L'API de recherche ne se parametre pas par prefixe ; on interroge donc par
    prefixe et on ne garde que les noms qui le commencent. C'est une approximation
    assumee : elle survole, elle ne prejuge pas.
    """
    trouves: dict[str, dict[str, Any]] = {}
    for prefixe in sorted(prefixes):
        charge = http_json(f"{CRATES_IO}?q={quote(prefixe)}&per_page=100")
        for crate in charge.get("crates", []):
            nom = crate.get("name", "")
            if nom.startswith(prefixe):
                trouves[nom] = crate
    return trouves


def extraire_membres(manifeste: str) -> list[str]:
    """Rend les noms de crate declares par un manifeste de workspace.

    Un manifeste racine de workspace porte `members = [ "crates/xxx", ... ]` ;
    le nom du crate est le dernier segment du chemin. Seule cette liste est
    lue : le manifeste contient aussi des URL (depot, documentation), dont les
    derniers segments ne sont pas des crates.

    La lecture se fait par motif de texte : le depot n'a pas de parseur TOML
    dans ses dependances, et seule la liste des membres compte.
    """
    debut = re.search(r"members\s*=\s*\[", manifeste)
    if not debut:
        return []
    fin = manifeste.find("]", debut.end())
    bloc = manifeste[debut.end():fin if fin > 0 else len(manifeste)]
    morceaux = re.findall(r'"([^"]+)"', bloc)
    return [morceau.rsplit("/", 1)[-1] for morceau in morceaux if "/" in morceau]


def prefixes_depuis_membres(membres: list[str]) -> set[str]:
    """Rend les prefixes de crates a interroger sur crates.io.

    Un crate publie peut porter un nom different de son repertoire de
    workspace (mesure : `ft-core` dans le workspace, `frankentorch-core` publie) ;
    on ajoute donc aussi le nom du projet lui-meme a la requete.
    """
    prefixes: set[str] = set()
    for membre in membres:
        prefixes.add(membre.split("-")[0])
    return prefixes


def mesurer(
    projet: Projet,
    depot_json: Callable[[str], dict[str, Any]] = http_json,
    depot_io: Callable[[str, str, str], str] = contenu_github,
) -> Mesure:
    """Mesure un projet : depot, licence, distribution, maturite.

    Aucune valeur n'est supposee : ce qui n'est pas repondu par la source reste
    vide, et le verdict s'en apercoit.
    """
    mesure = Mesure(projet=projet.depot, famille=projet.famille)
    depot = depot_json(f"{GITHUB_API}/repos/{projet.depot}")
    if not depot:
        mesure.verdict, mesure.motif = "ECARTER", "depot introuvable ou inaccessible"
        return mesure
    mesure.pousse_le = depot.get("pushed_at", "")
    mesure.etoiles = int(depot.get("stargazers_count", 0))
    mesure.issues_ouvertes = int(depot.get("open_issues_count", 0))
    mesure.licence_spdx_github = (depot.get("license") or {}).get("spdx_id") or "AUCUNE"
    sha = depot.get("default_branch", "main")
    licence = depot_io(projet.depot, "LICENSE", sha)
    if licence:
        analyse = detecter_rider(licence)
        mesure.licence_sha256 = hashlib.sha256(licence.encode("utf-8")).hexdigest()
        mesure.est_mit = analyse["est_mit"]
        mesure.rider = analyse["rider"]
        mesure.rider_bloque_acteurs_ia = analyse["bloque_acteurs_ia"]
        mesure.clauses = analyse["clauses"]
    manifeste = depot_io(projet.depot, "Cargo.toml", sha)
    if manifeste:
        mesure.membres = extraire_membres(manifeste)
        mesure.membres_workspace = len(mesure.membres)
        mesure.manifeste_paquet = "[package]" in manifeste
    return mesure


def repartir_par_depot(crates: dict[str, dict[str, Any]]) -> dict[str, list[dict[str, Any]]]:
    """Repartit les crates mesurees par depot d'origine.

    C'est le lien qui relie une crate publiee a son projet : crates.io porte
    l'URL du depot dans `repository`. Une crate sans `repository` n'est
    rattachee a personne -- elle sort du compte, au lieu d'etre comptee a tort.
    """
    par_depot: dict[str, list[dict[str, Any]]] = {}
    for nom, crate in crates.items():
        depot = (crate.get("repository") or "").removeprefix("https://github.com/")
        if not depot:
            continue
        par_depot.setdefault(depot, []).append(
            {
                "nom": nom,
                "version": crate.get("max_version", ""),
                "telechargements": crate.get("downloads", 0),
                "maj": (crate.get("updated_at") or "")[:10],
                "licence_crates_io": crate.get("license"),
            }
        )
    return par_depot


def mesurer_tous(
    projets: list[Projet],
    demande: dict[str, int] | None = None,
    charger_crates: Callable[[set[str]], dict[str, dict[str, Any]]] = demander_crates,
    mesurer_un: Callable[..., Mesure] = mesurer,
    porte_rider_levee: bool = PORTE_RIDER_LEVEE,
) -> list[Mesure]:
    """Mesure une liste de projets et rend leurs verdicts."""
    mesures_brutes = [mesurer_un(projet) for projet in projets]
    prefixes: set[str] = set()
    for mesure in mesures_brutes:
        prefixes |= prefixes_depuis_membres(mesure.membres)
        prefixes.add(mesure.projet.rsplit("/", 1)[-1])
    crates = charger_crates(prefixes)
    par_depot = repartir_par_depot(crates)
    mesures: list[Mesure] = []
    for mesure in mesures_brutes:
        mesure.crates_publiees = sorted(
            par_depot.get(mesure.projet, []), key=lambda c: c["telechargements"], reverse=True
        )
        mesure.licences_crates_io = sorted(
            {str(c["licence_crates_io"]) for c in mesure.crates_publiees}
        )
        mesure.demande_carnets = (demande or {}).get(mesure.famille, 0)
        mesure.verdict, mesure.motif = decider(mesure, porte_rider_levee)
        mesures.append(mesure)
    return mesures


def demande_du_corpus() -> dict[str, int]:
    """Rend, par famille Python, le nombre de carnets du corpus qui l'importent.

    L'organe natif du recensement fait la mesure ; on ne la reecrit pas.
    """
    from rust_ecosystem_census import census, iter_notebooks  # noqa: PLC0415

    statistiques = census(iter_notebooks())
    compteur: Counter[str] = Counter()
    for stats in statistiques.values():
        for module, nombre in stats.third_party.items():
            compteur[module] += nombre
    return {famille: compteur[famille] for famille in FAMILLES if compteur[famille]}


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : mesure les projets demandes et rend le tableau."""
    parseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parseur.add_argument(
        "--projets",
        required=True,
        help="liste depot=famille, separee par des virgules (ex : Dicklesworthstone/franken_numpy=numpy)",
    )
    parseur.add_argument("--markdown", action="store_true", help="rend le tableau markdown")
    parseur.add_argument("--json", action="store_true", help="rend la mesure en JSON")
    parseur.add_argument("--sans-demande", action="store_true", help="ne mesure pas la demande du corpus")
    parseur.add_argument(
        "--rider-bloquant",
        action="store_true",
        help=(
            "rejoue la lecture stricte d'avant la decision du mainteneur du 2026-12-21 : "
            "le rider bloque alors les acteurs automatises"
        ),
    )
    args = parseur.parse_args(argv)

    projets = []
    for entree in args.projets.split(","):
        if "=" not in entree:
            print(f"projet mal forme : {entree}", file=sys.stderr)
            return 2
        depot, famille = entree.split("=", 1)
        projets.append(Projet(depot=depot.strip(), famille=famille.strip()))

    demande = {} if args.sans_demande else demande_du_corpus()
    mesures = mesurer_tous(projets, demande, porte_rider_levee=not args.rider_bloquant)
    if args.json:
        print(json.dumps([asdict(m) for m in mesures], indent=2, ensure_ascii=False))
    else:
        print(tableau(mesures))
        for mesure in mesures:
            print(f"\n{mesure.projet} : {mesure.verdict} -- {mesure.motif}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
