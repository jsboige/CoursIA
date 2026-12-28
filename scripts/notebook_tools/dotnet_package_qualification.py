#!/usr/bin/env python3
"""Mesure des paquets NuGet en vue d'une adoption dans les jumeaux C# du cluster.

Jumeau de `rust_crate_qualification.py` (pendant Rust de #32250) pour la
qualification des bibliotheques .NET, livrable C de #34786.

Ce que cet outil mesure -- et ce qu'il ne mesure pas
-----------------------------------------------------
Il lit le registre NuGet, **sans jamais restaurer ni executer** le paquet :

- la surface de distribution : versions publiees, date de publication de la
  version demandee (registre, `registration5-semver1`) ;
- l'identite de licence : expression SPDX et URL de licence lues dans la
  fiche du paquet (`catalogEntry`), a la source ;
- les cadres cibles et les dependances de la version demandee, lus dans le
  fichier `.nuspec` de la version (conteneur plat) ;
- la demande du cluster : nombre de carnets du corpus qui chargent deja le
  paquet -- organe natif `rust_ecosystem_census.py`, reutilise tel quel.

Il ne rend **aucun verdict** : la qualification au sens de #34786 (amorce
executee sous `.net-csharp` sur un siege nomme) est une preuve d'execution,
pas une lecture de registre. La sortie dit ce qui est mesure ; la carte
de l'ecosysteme .NET tranche.

Sorties : tableau markdown par defaut, JSON avec `--json`.

Usage :

    python scripts/notebook_tools/dotnet_package_qualification.py \\
        --paquets MathNet.Numerics,ScottPlot=5.0.0

Une version omise designe la plus recente version stable publiee. Aucun
jeton n'est requis : le registre NuGet est public.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from dataclasses import asdict, dataclass, field
from typing import Any, Callable
NUGET_FLAT = "https://api.nuget.org/v3-flatcontainer"
NUGET_REGISTRATION = "https://api.nuget.org/v3/registration5-semver1"
USER_AGENT = "CoursIA-dotnet-package-qualification (repos jsboige/CoursIA)"


@dataclass
class PaquetDemande:
    """Un paquet a mesurer : son nom et, eventuellement, sa version epinglee."""

    nom: str
    version: str = ""


@dataclass
class Dependance:
    """Une dependance declaree par un .nuspec, pour un cadre donne."""

    nom: str
    plage: str = ""
    cadre: str = ""


@dataclass
class Mesure:
    """Tout ce qui est mesure sur un paquet -- aucune valeur supposee.

    Ce qui n'est pas repondu par le registre reste vide ; le champ `trouve`
    distingue un paquet absent d'une mesure reussie mais incomplète.
    """

    paquet: str
    version_demandee: str = ""
    version: str = ""
    trouve: bool = False
    motif: str = ""
    date_publication: str = ""
    licence: str = ""
    licence_url: str = ""
    cadres_cibles: list[str] = field(default_factory=list)
    dependances: list[Dependance] = field(default_factory=list)
    description: str = ""
    auteurs: str = ""
    url_projet: str = ""
    versions_publiees: int = 0
    versions_stables: int = 0
    demande_carnets: int = 0


# --------------------------------------------------------------------------- IO


class NonMesurable(Exception):
    """Le registre n'a pas rendu une reponse exploitable (delai depasse ou
    charge non JSON) : la mesure n'a pas eu lieu, ce n'est pas un paquet absent."""


def _http(url: str) -> bytes:
    """Recupere une URL du registre NuGet (public, sans jeton)."""
    requete = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(requete, timeout=30) as reponse:  # noqa: S310
        return reponse.read()


def http_json(url: str) -> dict[str, Any]:
    """Retourne la charge JSON d'une URL ; une charge vide si l'URL repond 404.

    Un delai depasse ou une charge non JSON leve `NonMesurable` : le registre
    a repondu sans que la mesure soit possible, sans erreur Python brute.
    """
    try:
        return json.loads(_http(url).decode("utf-8"))
    except urllib.error.HTTPError as erreur:
        if erreur.code == 404:
            return {}
        raise
    except (urllib.error.URLError, TimeoutError, json.JSONDecodeError) as erreur:
        raise NonMesurable(f"reponse non mesurable pour {url} : {erreur}") from erreur


def http_texte(url: str) -> str:
    """Retourne le texte d'une URL ; une chaine vide si l'URL repond 404."""
    try:
        return _http(url).decode("utf-8", errors="replace")
    except urllib.error.HTTPError as erreur:
        if erreur.code == 404:
            return ""
        raise
    except (urllib.error.URLError, TimeoutError) as erreur:
        raise NonMesurable(f"reponse non mesurable pour {url} : {erreur}") from erreur


# ------------------------------------------------------------ fonctions pures


def est_prerelease(version: str) -> bool:
    """Une version est une prerelease si son coeur porte un suffixe `-...`.

    Les metadonnees de build (`+...`) sont ecartees avant le test : un tiret
    qu'elles portent ne fait pas d'une version stable une prerelease.
    """
    coeur, _, _ = version.partition("+")
    return "-" in coeur


def _cle_version(version: str) -> tuple[Any, ...]:
    """Cle de tri semver simple : coeur numerique, puis stabilite.

    Une version stable trie toujours apres ses prereleases du meme coeur
    (`5.0.0` apres `5.0.0-beta1`) ; les suffixes de prerelease se comparent
    comme des chaines. Seul l'ordre compte, pas la fidelite semver complete.
    """
    # Les metadonnees de build (`+...`) ne portent pas de sens d'ordre semver :
    # elles sont ecartees avant toute comparaison.
    version, _, _ = version.partition("+")
    coeur, sep, suffixe = version.partition("-")
    # Chaque segment numerique devient un triplet homogene (1, valeur, "") et
    # chaque segment non numerique (0, 0, texte) : comparer deux versions
    # aux formes inattendues ne leve plus TypeError, le segment numerique
    # prime sur le non numerique a position egale.
    morceaux: list[tuple[int, int, str]] = []
    for morceau in coeur.split("."):
        if morceau.isdigit():
            morceaux.append((1, int(morceau), ""))
        else:
            morceaux.append((0, 0, morceau))
    # 1 pour stable, 0 pour prerelease : la stable domine a coeur egal.
    morceaux.append((1, 0, "") if not sep else (0, 0, ""))
    if sep:
        morceaux.append((1, 0, suffixe))
    return tuple(morceaux)


def version_la_plus_recente_stable(versions: list[str]) -> str:
    """Rend la plus recente version stable de la liste, ou "" si aucune."""
    stables = [v for v in versions if not est_prerelease(v)]
    if not stables:
        return ""
    return max(stables, key=_cle_version)


def analyser_nuspec(texte: str) -> dict[str, Any]:
    """Lit un fichier `.nuspec` et rend licence, cadres, dependances.

    Les dependances d'un paquet multi-cadres vivent dans des groupes
    `<dependency ... targetFramework="netstandard2.0" />` ; un paquet a
    cadre unique les porte au niveau de `<dependencies>` sans attribut.
    Les deux formes sont lues. Un texte qui n'est pas du XML rend un
    dictionnaire vide : rien n'est suppose.
    """
    try:
        racine = ET.fromstring(texte)
    except ET.ParseError:
        return {}

    def local(tag: str) -> str:
        return tag.rsplit("}", 1)[-1]

    def enfants(element: ET.Element, nom: str) -> list[ET.Element]:
        return [e for e in list(element) if local(e.tag) == nom]

    def descendant(element: ET.Element, nom: str) -> ET.Element | None:
        for candidat in element.iter():
            if local(candidat.tag) == nom:
                return candidat
        return None

    def texte_de(element: ET.Element, chemin: list[str]) -> str:
        courant = element
        for pas in chemin:
            suivants = enfants(courant, pas)
            if not suivants:
                return ""
            courant = suivants[0]
        return (courant.text or "").strip()

    metadonnees = descendant(racine, "metadata")
    if metadonnees is None:
        return {}

    cadres: list[str] = []
    dependances: list[Dependance] = []
    blocs = enfants(metadonnees, "dependencies")
    bloc = blocs[0] if blocs else None
    if bloc is not None:
        for groupe in enfants(bloc, "group"):
            cadre = groupe.get("targetFramework", "")
            for dep in enfants(groupe, "dependency"):
                dependances.append(
                    Dependance(
                        nom=dep.get("id", ""),
                        plage=dep.get("version", ""),
                        cadre=cadre,
                    )
                )
        # Dependances sans groupe : cadres implicites (paquet mono-cadre).
        for dep in enfants(bloc, "dependency"):
            dependances.append(
                Dependance(nom=dep.get("id", ""), plage=dep.get("version", ""), cadre="")
            )
        # Les cadres se lisent aussi dans les groupes de framework.
        for groupe in enfants(bloc, "group"):
            if groupe.get("targetFramework"):
                cadres.append(groupe.get("targetFramework", ""))
    # targetFramework porte par les dependances sans groupe n'est pas un cadre
    # cible : on ne le devine pas. Si aucun groupe, on laisse la liste vide
    # plutot que d'inventer un cadre.

    licence = texte_de(metadonnees, ["license"])
    # Un nom de fichier de licence (`LICENSE`, `LICENSE.md`) n'est pas une
    # expression SPDX : il ne dit rien de la licence, on le laisse vide
    # plutot que de publier un nom de fichier comme une licence. Le nom est
    # garde a part (`licence_fichier`) pour que la mesure affiche « fichier
    # LICENSE, à lire » au lieu de « inconnue » (cas pythonnet 3.1.0, #34974).
    licence_fichier = ""
    if re.fullmatch(r"(?i)(LICENSE|LICENCE)(\.\w+)?", licence):
        licence_fichier = licence
        licence = ""
    licence_url = texte_de(metadonnees, ["licenseUrl"])
    return {
        "licence": licence,
        "licence_fichier": licence_fichier,
        "licence_url": licence_url,
        "description": texte_de(metadonnees, ["description"]),
        "auteurs": texte_de(metadonnees, ["authors"]),
        "url_projet": texte_de(metadonnees, ["projectUrl"]),
        "cadres_cibles": cadres,
        "dependances": dependances,
    }


def extraire_dependances_cadre(
    dependances: list[Dependance],
) -> list[dict[str, str]]:
    """Rend les dependances sous forme de dictionnaires JSON-sérialisables."""
    return [
        {"nom": d.nom, "plage": d.plage, "cadre": d.cadre} for d in dependances
    ]


# ------------------------------------------------------------------ mesures


def versions_du_paquet(nom: str, charger: Callable[[str], dict[str, Any]] = http_json) -> list[str]:
    """Rend la liste des versions publiees d'un paquet (registre plat)."""
    charge = charger(f"{NUGET_FLAT}/{nom.lower()}/index.json")
    versions = charge.get("versions", [])
    return [str(v) for v in versions if isinstance(v, str)]


def fiche_de_version(
    nom: str,
    version: str,
    charger: Callable[[str], dict[str, Any]] = http_json,
    _vu: set[str] | None = None,
) -> dict[str, Any]:
    """Rend la fiche d'une version : date de publication, licence.

    La feuille du registre porte `published` et une `catalogEntry` qui est
    une URL vers la fiche complete (licence, cadres, dependances) ; on la
    suit. En repli, on descend les pages (`lower`/`upper`) jusqu'aux
    feuilles porteuses d'une `catalogEntry` embarquee, et on s'arrete a la
    feuille de la version demandee.
    """
    if _vu is None:
        _vu = set()
    url = f"{NUGET_REGISTRATION}/{nom.lower()}/{version.lower()}.json"
    if url in _vu:
        return {}
    _vu.add(url)
    charge = charger(url)
    if "catalogEntry" in charge or "published" in charge:
        return _resoudre_feuille(charge, charger, _vu)
    for item in charge.get("items", []):
        if isinstance(item, dict) and "catalogEntry" in item:
            entree = _resoudre_feuille(item, charger, _vu)
            if entree and str(entree.get("version", "")).lower() == version.lower():
                return entree
        elif isinstance(item, dict) and item.get("@id"):
            entree = fiche_de_version_pour_page(item["@id"], version, charger, _vu)
            if entree:
                return entree
    return {}


def _resoudre_feuille(
    feuille: dict[str, Any],
    charger: Callable[[str], dict[str, Any]],
    _vu: set[str],
) -> dict[str, Any]:
    """Fusionne une feuille du registre avec sa fiche complete, si elle est une URL.

    La feuille porte `published` ; sa `catalogEntry` est soit un objet
    embarque, soit une URL a suivre. Le resultat porte les deux, la fiche
    complete prime en cas de doublon.
    """
    fiche = dict(feuille)
    cible = feuille.get("catalogEntry")
    if isinstance(cible, str) and cible and cible not in _vu:
        _vu.add(cible)
        complete = charger(cible)
        if isinstance(complete, dict):
            fiche.update(complete)
    elif isinstance(cible, dict):
        fiche.update(cible)
    return fiche


def fiche_de_version_pour_page(
    url_page: str,
    version: str,
    charger: Callable[[str], dict[str, Any]] = http_json,
    _vu: set[str] | None = None,
) -> dict[str, Any]:
    """Descend une page du registre a la recherche de la feuille demandee."""
    if _vu is None:
        _vu = set()
    if url_page in _vu:
        return {}
    _vu.add(url_page)
    charge = charger(url_page)
    for item in charge.get("items", []):
        if not isinstance(item, dict):
            continue
        if "catalogEntry" in item or "published" in item:
            entree = _resoudre_feuille(item, charger, _vu)
            if str(entree.get("version", "")).lower() == version.lower():
                return entree
        elif item.get("@id"):
            entree = fiche_de_version_pour_page(item["@id"], version, charger, _vu)
            if entree:
                return entree
    return {}


def nuspec_de_version(
    nom: str,
    version: str,
    charger: Callable[[str], str] = http_texte,
) -> str:
    """Rend le `.nuspec` d'une version depuis le conteneur plat."""
    return charger(f"{NUGET_FLAT}/{nom.lower()}/{version.lower()}/{nom.lower()}.nuspec")


def mesurer(
    demande: PaquetDemande,
    versions_chargeur: Callable[[str], dict[str, Any]] = http_json,
    fiche_chargeur: Callable[[str], dict[str, Any]] = http_json,
    texte_chargeur: Callable[[str], str] = http_texte,
) -> Mesure:
    """Mesure un paquet : versions, fiche de la version, .nuspec.

    Aucune valeur n'est supposee : un paquet absent du registre donne
    `trouve=False` avec le motif, une version absente idem. La version
    demandee est epinglée telle quelle ; sans version, c'est la plus
    recente stable, jamais la plus recente prerelease.
    """
    mesure = Mesure(paquet=demande.nom, version_demandee=demande.version)
    versions = versions_du_paquet(demande.nom, versions_chargeur)
    mesure.versions_publiees = len(versions)
    mesure.versions_stables = sum(1 for v in versions if not est_prerelease(v))
    if not versions:
        mesure.motif = "paquet absent du registre NuGet"
        return mesure
    if demande.version:
        if demande.version not in versions:
            mesure.motif = f"version {demande.version} absente du registre"
            return mesure
        mesure.version = demande.version
    else:
        mesure.version = version_la_plus_recente_stable(versions)
        if not mesure.version:
            mesure.motif = "aucune version stable publiee"
            return mesure
    mesure.trouve = True

    fiche = fiche_de_version(demande.nom, mesure.version, fiche_chargeur)
    if fiche:
        mesure.date_publication = str(fiche.get("published", "") or "")
        mesure.licence = str(fiche.get("licenseExpression", "") or "")
        mesure.licence_url = str(fiche.get("licenseUrl", "") or "")

    nuspec = nuspec_de_version(demande.nom, mesure.version, texte_chargeur)
    if nuspec:
        analyse = analyser_nuspec(nuspec)
        # La licence du .nuspec fait foi quand la fiche ne la porte pas :
        # les deux sont lus a la source, la fiche d'abord.
        if not mesure.licence and analyse.get("licence"):
            mesure.licence = str(analyse["licence"])
        # Licence declaree par fichier : le nom du fichier n'est pas une
        # expression SPDX, on le dit tel quel plutot que de rendre « inconnue ».
        if not mesure.licence and analyse.get("licence_fichier"):
            mesure.licence = f"fichier {analyse['licence_fichier']}, à lire"
        if not mesure.licence_url and analyse.get("licence_url"):
            mesure.licence_url = str(analyse["licence_url"])
        mesure.cadres_cibles = [str(c) for c in analyse.get("cadres_cibles", [])]
        mesure.dependances = list(analyse.get("dependances", []))
        mesure.description = str(analyse.get("description", ""))
        mesure.auteurs = str(analyse.get("auteurs", ""))
        mesure.url_projet = str(analyse.get("url_projet", ""))
    return mesure


def tableau(mesures: list[Mesure]) -> str:
    """Rend le tableau markdown de mesure (aucun verdict)."""
    entetes = (
        "| paquet | version | publie le | licence | cadres cibles | dependances | "
        "versions | demande |\n|---|---|---|---|---|---|---:|---:|"
    )
    lignes = []
    for mesure in mesures:
        if not mesure.trouve:
            lignes.append(f"| `{mesure.paquet}` | — | — | — | — | — | — | — |")
            continue
        cadres = ", ".join(mesure.cadres_cibles) or "non lus"
        dependances = ", ".join(f"{d.nom} {d.plage}".strip() for d in mesure.dependances[:3])
        if len(mesure.dependances) > 3:
            dependances += f" (+{len(mesure.dependances) - 3})"
        lignes.append(
            f"| `{mesure.paquet}` | {mesure.version} | {mesure.date_publication[:10]} | "
            f"{mesure.licence or 'inconnue'} | {cadres} | {dependances or 'aucune'} | "
            f"{mesure.versions_stables}/{mesure.versions_publiees} | {mesure.demande_carnets} |"
        )
    return "\n".join([entetes, *lignes])


def mesure_json(mesure: Mesure) -> dict[str, Any]:
    """Rend une mesure en dictionnaire JSON-sérialisable."""
    donnees = asdict(mesure)
    donnees["dependances"] = extraire_dependances_cadre(mesure.dependances)
    return donnees


def demande_du_corpus(paquets: set[str]) -> dict[str, int]:
    """Rend, par paquet NuGet, le nombre de carnets du corpus qui le chargent.

    L'organe natif du recensement fait la mesure ; on ne la reecrit pas.
    """
    from rust_ecosystem_census import census, iter_notebooks  # noqa: PLC0415

    statistiques = census(iter_notebooks())
    compteur: dict[str, int] = {}
    for stats in statistiques.values():
        for nom, nombre in stats.nuget.items():
            compteur[nom.lower()] = compteur.get(nom.lower(), 0) + nombre
    return {nom: compteur.get(nom.lower(), 0) for nom in paquets}


def main(argv: list[str] | None = None) -> int:
    """Point d'entree : mesure les paquets demandes et rend le tableau."""
    parseur = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parseur.add_argument(
        "--paquets",
        required=True,
        help="liste nom ou nom=version, separee par des virgules (ex : MathNet.Numerics,ScottPlot=5.0.0)",
    )
    parseur.add_argument("--json", action="store_true", help="rend la mesure en JSON")
    parseur.add_argument(
        "--sans-demande",
        action="store_true",
        help="ne mesure pas la demande du corpus (pas de parcours du depot)",
    )
    args = parseur.parse_args(argv)

    demandes: list[PaquetDemande] = []
    for entree in args.paquets.split(","):
        entree = entree.strip()
        if not entree:
            continue
        nom, sep, version = entree.partition("=")
        demandes.append(PaquetDemande(nom=nom.strip(), version=version.strip() if sep else ""))
    if not demandes:
        print("aucun paquet demande", file=sys.stderr)
        return 2

    try:
        mesures = [mesurer(d) for d in demandes]
        if not args.sans_demande:
            demande = demande_du_corpus({d.nom for d in demandes})
            for mesure in mesures:
                mesure.demande_carnets = demande.get(mesure.paquet, 0)
    except urllib.error.URLError as erreur:
        # Registre injoignable ou reponse autre que 404 : rien n'a ete
        # mesure. Message d'une ligne et code distinct de celui d'une
        # mesure faite (0) ou d'une demande vide (2).
        print(f"registre NuGet injoignable : {erreur}", file=sys.stderr)
        return 3
    except NonMesurable as erreur:
        # Delai depasse ou reponse non JSON : la mesure n'a pas eu lieu.
        # Meme code 3, message distinct : ce n'est pas un registre absent.
        print(f"mesure non mesurable : {erreur}", file=sys.stderr)
        return 3
    if args.json:
        print(json.dumps([mesure_json(m) for m in mesures], indent=2, ensure_ascii=False))
    else:
        print(tableau(mesures))
        for mesure in mesures:
            if not mesure.trouve:
                print(f"\n{mesure.paquet} : introuvable -- {mesure.motif}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
