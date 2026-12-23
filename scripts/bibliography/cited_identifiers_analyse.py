#!/usr/bin/env python3
"""La COUCHE D'ANALYSE des identifiants cites (#26364, tranche T7).

Ce module porte la part qui DECIDE de l'organe
`scripts/bibliography/scan_cited_identifiers.py` : formes capturees et
nettoyage des DOI, decoupage d'un texte en occurrences, ancrage d'une ligne
de catalogue, jointure du gisement cite, normalisation des titres, lecture
des reponses Atom de l'API arXiv et des fiches Crossref / DataCite, verdict
de detention `DETENU` / `ABSENT` / `NON_RESOLU`, colonnes des tables A1 et
avertissement de catalogue vide.

Le module est PUR : il recoit du texte ou des structures deja lues et rend
des structures. Aucune lecture ni ecriture de fichier, aucun appel reseau,
aucune lecture de l'horloge, aucune journalisation, aucun `print`, aucun
code de sortie. L'organe MESURE (fichiers, API, cache, sorties) ; ce module
DECIDE. Il n'importe jamais l'organe.

Les fonctions de l'organe qui ont un coeur de decision pur le confient ici
et gardent leur enveloppe d'entree-sortie : `_fiche_crossref`,
`_fiche_datacite` et `_ecrire_table_csv` restent dans l'organe et appellent
respectivement `fiche_crossref_depuis_json`, `fiche_datacite_depuis_json`
et `preparer_table_csv`. Les fonctions reellement impures (`census`,
`charger_catalogue`, `resoudre_arxiv`, `resoudre_dois`,
`inventaire_gisement`, `fichiers_a_balayer`, `_ecrire_csv`,
`_appliquer_resolution`, `main`, ...) restent dans l'organe.
"""
from __future__ import annotations

import json
import re
import unicodedata
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path


#: Forme URL : `arxiv.org/abs/2401.05375`, `arxiv.org/pdf/2401.05375v2`.
ARXIV_URL_RE = re.compile(
    r"arxiv\.org/(?:abs|pdf|html|format)/(\d{4}\.\d{4,5})", re.IGNORECASE)

#: Forme tampon : `arXiv:2401.05375`, `arXiv 2401.05375`, `arXiv:2401.05375v2`.
ARXIV_TAMPON_RE = re.compile(r"\barXiv[:\s]\s*(\d{4}\.\d{4,5})", re.IGNORECASE)

#: Forme legacy : `arXiv:cs/0011047` — le prefixe d'archive fait partie de
#: l'identifiant (l'API arXiv rejette l'identifiant reduit a ses 7 chiffres).
ARXIV_LEGACY_RE = re.compile(
    r"\barXiv[:\s]\s*((?:[a-z\-]+(?:\.[A-Z]{2})?/\d{7}))", re.IGNORECASE)

#: DOI marque : `https://doi.org/10.1000/x`, `DOI: 10.1000/x`.
#: Les parentheses sont **autorisees** dans le suffixe : un DOI Elsevier
#: (`10.1016/0304-4068(74)90217-3`) les porte legitimement. Les exclure
#: tronquait l'identifiant a `10.1016/0304-4068(74` (mesure : 2 DOI
#: tronques dans le census du 14/11).
DOI_MARQUE_RE = re.compile(
    r"(?:doi\.org/|doi\s*[:=]\s*|DOI\s*[:=]\s*)(10\.\d{4,9}/[^\s\"'`<>,;]+)",
    re.IGNORECASE)

#: DOI nu : `10.1000/x` sans marqueur — confiance standard (bruit possible).
DOI_NU_RE = re.compile(r"\b(10\.\d{4,9}/[^\s\"'`<>,;]+)", re.IGNORECASE)


#: Identifiant arXiv nu, sans marqueur — hors registre, sur-compte en masse.
ARXIV_NU_RE = re.compile(r"\b(\d{4}\.\d{4,5})\b")

#: Longueur du contexte conserve autour d'une occurrence.
RAYON_CONTEXTE = 120


def _nettoyer_doi(brut: str) -> str:
    """Retire la ponctuation terminale avalée par la regex.

    Les parentheses ne sont retirées que lorsqu'elles sont **déséquilibrées** :
    une parenthese fermante non ouvrante appartient a la ponctuation de la
    citation, une parenthese interne (`0304-4068(74)90217-3`) appartient au
    DOI.

    Les **liens markdown** sont également tronques : le DOI d'un lien
    `[texte](https://doi.org/10.4230/dagrep.9.2.27)` est capture avec son
    residu `](https://doi.org/...)`. Mesure du 2026-11-14 : 33 des 46 DOI
    declares `NON_RESOLU` portaient ce residu, qui les rendait
    introuvables alors qu'ils se resolvent.
    """
    doi = brut.strip()
    # Residu d'un lien markdown : `10.x/y](https://doi.org/10.x/y)`.
    if "](" in doi:
        doi = doi.split("](", 1)[0]
    doi = doi.rstrip(".,;:").strip().strip("`\"'")
    # Emphasis markdown : `10.x/y*`.
    doi = doi.rstrip("*").strip()
    while doi.endswith(")") and doi.count(")") > doi.count("("):
        doi = doi[:-1].rstrip(".,;:").strip()
    return doi.lower()


def _doi_valide(brut: str) -> bool:
    """Un DOI a-t-il un suffixe plausible ?

    La forme nue d'un DOI (`10.1002/...`, `10.1000/x`) circule dans les
    docstrings et les fixtures de test : la capturer sans la filtrer ferait
    compter des DOI inexistants. Un suffixe de moins de quatre caractères, ou
    fait uniquement de ponctuation, n'est pas un suffixe de DOI.
    """
    doi = _nettoyer_doi(brut)
    if "/" not in doi:
        return False
    suffixe = doi.split("/", 1)[1].strip().strip("`\"'")
    if len(suffixe) < 4:
        return False
    return any(c.isalnum() for c in suffixe)


def normaliser_arxiv(brut: str) -> str:
    """Forme de comparaison d'un identifiant arXiv (minuscules, sans version).

    Le prefixe d'archive est conserve dans l'identifiant (l'API le exige) mais
    la **cle** de comparaison ne retient que le segment numerique terminal :
    `cs/0011047` et `0011047` designent le meme article.
    """
    return re.sub(r"v\d+$", "", brut.strip().lower())


def cle_arxiv(brut: str) -> str:
    """Cle de jointure d'un identifiant arXiv (segment numerique terminal)."""
    return normaliser_arxiv(brut).rsplit("/", 1)[-1]


@dataclass
class Occurrence:
    """Une occurrence d'identifiant, avec sa provenance."""

    type_id: str
    identifiant: str
    forme: str
    fichier: str
    contexte: str = ""
    confiance: str = "elevee"


@dataclass
class Entree:
    """Un identifiant cite, avec son etat agrege."""

    type_id: str
    identifiant: str
    formes: set[str] = field(default_factory=set)
    fichiers: set[str] = field(default_factory=set)
    occurrences: int = 0
    exemple_fichier: str = ""
    exemple_contexte: str = ""


def _contexte(texte: str, debut: int, fin: int) -> str:
    """Fragment lisible autour d'une occurrence."""
    fragment = texte[max(0, debut - 60):fin + 60]
    compact = re.sub(r"\s+", " ", fragment).strip()
    if len(compact) <= RAYON_CONTEXTE:
        return compact
    return compact[:RAYON_CONTEXTE - 3] + "..."


def extraire(texte: str, fichier: str, nu_arxiv: bool = False) -> list[Occurrence]:
    """Toutes les occurrences d'identifiants dans un texte.

    Chaque forme est capturee une fois : un identifiant cite sous les deux
    formes (tampon + URL dans la meme cellule) compte deux occurrences, mais
    une seule entree.
    """
    trouvees: list[Occurrence] = []

    def ajouter(type_id: str, identifiant: str, forme: str, debut: int, fin: int,
                confiance: str = "elevee") -> None:
        trouvees.append(Occurrence(
            type_id=type_id, identifiant=identifiant, forme=forme,
            fichier=fichier, contexte=_contexte(texte, debut, fin),
            confiance=confiance))

    for m in ARXIV_URL_RE.finditer(texte):
        ajouter("arxiv", m.group(1), "url", m.start(), m.end())
    for m in ARXIV_TAMPON_RE.finditer(texte):
        ajouter("arxiv", m.group(1), "tampon", m.start(), m.end())
    for m in ARXIV_LEGACY_RE.finditer(texte):
        ajouter("arxiv", m.group(1), "legacy", m.start(), m.end())
    for m in DOI_MARQUE_RE.finditer(texte):
        if _doi_valide(m.group(1)):
            ajouter("doi", _nettoyer_doi(m.group(1)), "doi_marque", m.start(), m.end())
    for m in DOI_NU_RE.finditer(texte):
        if _doi_valide(m.group(1)):
            ajouter("doi", _nettoyer_doi(m.group(1)), "doi_nu", m.start(), m.end(),
                    confiance="standard")
    if nu_arxiv:
        for m in ARXIV_NU_RE.finditer(texte):
            ajouter("arxiv", m.group(1), "nu", m.start(), m.end(),
                    confiance="standard")
    return trouvees


def _identifiant_valide(valeur: str) -> bool:
    """Un champ identifiant plausible (arXiv ou DOI) ?"""
    valeur = valeur.strip()
    if not valeur:
        return False
    return bool(re.match(r"^\d{4}\.\d{4,5}$", valeur)
                or re.match(r"^10\.\d{4,9}/\S+$", valeur, re.IGNORECASE))


def _ancrer(champs: list[str]) -> dict | None:
    """Ancre une ligne de catalogue sur ses colonnes.

    Une ligne bien formee a autant de champs que l'entete. Une ligne dont le
    chemin contient une **virgule non quotee** en a un de plus, et toutes les
    colonnes sont decalees d'un rang : le catalogue du 2026-10-25 en porte une
    (`... (arXiv 2403.06629v6, OA).pdf,arxiv,2403.06629,...`). Sans reparation,
    l'identifiant `2403.06629` passerait pour absent du catalogue alors que
    le gisement le detient.

    La reparation est un **ancrage par la queue** : on cherche le dernier
    champ de la ligne qui porte un type d'identifiant (`arxiv` ou `doi`) suivi
    d'un identifiant plausible ; tout ce qui precede est le chemin.
    """
    if not champs:
        return None
    for i in range(len(champs) - 2, -1, -1):
        if champs[i].strip() not in ("arxiv", "doi"):
            continue
        if not _identifiant_valide(champs[i + 1]):
            continue
        chemin = ",".join(champs[:i]).strip()
        return {
            "chemin_gisement": chemin,
            "type_id": champs[i].strip(),
            "id": champs[i + 1].strip(),
            "source_extraction": champs[i + 2].strip() if i + 2 < len(champs) else "",
            "confiance": champs[i + 3].strip() if i + 3 < len(champs) else "",
            "contexte": ",".join(c.strip() for c in champs[i + 4:]) if i + 4 < len(champs) else "",
            "repare": i != 1,
        }
    return None


def table_du_gisement(entrees: dict[tuple[str, str], Entree],
                      index: dict[tuple[str, str], dict]) -> list[dict]:
    """Table du gisement citee par chemin : une ligne par identifiant cite."""
    lignes: list[dict] = []
    for (type_id, identifiant), entree in entrees.items():
        cle = (type_id, identifiant.lower())
        if type_id == "arxiv":
            cle = ("arxiv", cle_arxiv(identifiant))
        fiche = index.get(cle)
        lignes.append({
            "type_id": type_id,
            "id": identifiant,
            "statut": "DETENU_CATALOGUE" if fiche else "ABSENT_CATALOGUE",
            "chemin_gisement": fiche["chemin_gisement"] if fiche else "",
            "source_extraction": fiche["source_extraction"] if fiche else "",
            "confiance_catalogue": fiche["confiance"] if fiche else "",
            "nb_fichiers": len(entree.fichiers),
            "nb_occurrences": entree.occurrences,
            "formes": "|".join(sorted(entree.formes)),
            "exemple_fichier": entree.exemple_fichier,
            "exemple_contexte": entree.exemple_contexte,
        })
    lignes.sort(key=lambda l: (l["type_id"], l["statut"], l["id"]))
    return lignes


def normaliser_texte(valeur: str) -> str:
    """Cle de comparaison : minuscules, sans accent, seuls alphanumeriques.

    Le titre d'une publication et le titre d'un nom de fichier canonique ne
    s'ecrivent pas de la meme facon (``Attention is All you need`` contre
    ``2017 - Attention is All you need.pdf``). La comparaison de detention
    doit porter sur une forme insensible a la casse, aux accents et a la
    ponctuation.
    """
    decompose = unicodedata.normalize("NFKD", valeur)
    sans_accent = "".join(c for c in decompose if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]+", " ", sans_accent.lower()).strip()


def _parser_arxiv(contenu: bytes) -> list[tuple[str, dict]]:
    """Extrait `(identifiant, fiche)` d'une reponse Atom de l'API arXiv."""
    racine = ET.fromstring(contenu)
    atom = "{http://www.w3.org/2005/Atom}"
    arxiv = "{http://arxiv.org/schemas/atom}"
    sortie: list[tuple[str, dict]] = []
    for entree in racine.findall(f"{atom}entry"):
        brut = (entree.findtext(f"{atom}id") or "").strip()
        identifiant = brut.rsplit("/abs/", 1)[-1]
        identifiant = re.sub(r"v\d+$", "", identifiant)
        if not identifiant:
            continue
        auteurs = [n.text.strip() for n in entree.findall(f"{atom}author/{atom}name")
                   if n.text and n.text.strip()]
        publie = (entree.findtext(f"{atom}published") or "")[:4]
        sortie.append((identifiant, {
            "titre": " ".join((entree.findtext(f"{atom}title") or "").split()),
            "auteurs": auteurs,
            "auteur": auteurs[0] if auteurs else "",
            "annee": publie,
            "doi_publie": (entree.findtext(f"{arxiv}doi") or "").strip(),
            "revue": (entree.findtext(f"{arxiv}journal_ref") or "").strip(),
        }))
    return sortie


def fiche_crossref_depuis_json(contenu: bytes) -> dict | None:
    """Fiche `(auteur, titre, annee)` depuis la reponse JSON de Crossref.

    Coeur PUR de `_fiche_crossref` : l'organe appelle l'API (le client est
    injecte pour les tests) et passe ici les octets recus. Rend `None` si la
    reponse n'a pas la forme attendue.
    """
    try:
        message = json.loads(contenu.decode("utf-8"))["message"]
    except (ValueError, KeyError, TypeError):
        return None
    titres = message.get("title") or []
    auteurs = []
    for auteur in message.get("author") or []:
        nom = " ".join(part for part in (auteur.get("given"), auteur.get("family"))
                        if part)
        if nom:
            auteurs.append(nom.strip())
    annee = ""
    for cle in ("published-print", "published-online", "issued", "created"):
        parties = (message.get(cle) or {}).get("date-parts") or []
        if parties and parties[0]:
            annee = str(parties[0][0])
            break
    return {
        "titre": " ".join((titres[0] if titres else "").split()),
        "auteurs": auteurs,
        "auteur": auteurs[0] if auteurs else "",
        "annee": annee,
        "revue": (message.get("container-title") or [""])[0],
        "source_api": "CROSSREF",
    }


def fiche_datacite_depuis_json(contenu: bytes) -> dict | None:
    """Fiche `(auteur, titre, annee)` depuis la reponse JSON de DataCite.

    Coeur PUR de `_fiche_datacite` : DataCite rend une structure differente
    de Crossref -- les attributs sont dans `data.attributes`, les auteurs
    dans `creators`, l'annee de publication dans `published`.
    """
    try:
        attributs = json.loads(contenu.decode("utf-8"))["data"]["attributes"]
    except (ValueError, KeyError, TypeError):
        return None
    titres = attributs.get("titles") or []
    titre = ""
    if titres:
        titre = " ".join((titres[0].get("title") or "").split())
    auteurs = []
    for createur in attributs.get("creators") or []:
        nom = (createur.get("name") or "").strip()
        if nom:
            auteurs.append(nom)
    annee = ""
    for cle in ("published", "created", "registered"):
        valeur = attributs.get(cle) or ""
        if isinstance(valeur, str) and len(valeur) >= 4 and valeur[:4].isdigit():
            annee = valeur[:4]
            break
    if not titre and not auteurs:
        return None
    conteneur = attributs.get("container") or {}
    return {
        "titre": titre,
        "auteurs": auteurs,
        "auteur": auteurs[0] if auteurs else "",
        "annee": annee,
        "revue": (conteneur.get("title") or "").strip(),
        "source_api": "DATACITE",
    }


def _titre_du_fichier(nom: str) -> tuple[str, str, str]:
    """Decoupe un nom canonique ``YYYY - Auteur(s) - Titre.pdf``."""
    corps = Path(nom).stem
    morceaux = [m.strip() for m in corps.split(" - ")]
    if len(morceaux) >= 3:
        annee, auteurs, titre = morceaux[0], morceaux[1], " - ".join(morceaux[2:])
    elif len(morceaux) == 2:
        annee, auteurs, titre = morceaux[0], "", morceaux[1]
    else:
        annee, auteurs, titre = "", "", corps
    return annee, auteurs, titre


def _rapprocher_titre(titre: str, inventaire: list[dict]) -> dict | None:
    """Cherche un document du gisement par titre normalise.

    Deux niveaux : l'egalite exacte (le titre **est** celui du document) et
    l'inclusion (le titre du document contient le titre resolu, ou l'inverse,
    sur au moins 40 caracteres -- en dessous, la coincidence est trop faible
    pour etre une preuve de detention).
    """
    cle = normaliser_texte(titre)
    if not cle:
        return None
    for fiche in inventaire:
        if fiche["cle"] == cle:
            return {"fiche": fiche, "preuve": "TITRE_EXACT"}
    for fiche in inventaire:
        autre = fiche["cle"]
        if len(cle) >= 40 and len(autre) >= 40 and (cle in autre or autre in cle):
            return {"fiche": fiche, "preuve": "TITRE_PARTIEL"}
    return None


def statuts_resolus(lignes: list[dict], resolus_arxiv: dict[str, dict],
                    resolus_dois: dict[str, dict],
                    inventaire: list[dict]) -> list[dict]:
    """Enrichit la table du gisement d'un verdict par identifiant cite.

    Verdicts :

    - ``DETENU``  -- le document est dans le gisement (identifiant au
      catalogue A5, ou titre rapproche d'un nom de fichier canonique) ;
    - ``ABSENT``  -- l'identifiant se resout (metadonnees obtenues) mais
      aucun document correspondant n'est detecte dans le gisement ;
    - ``NON_RESOLU`` -- l'identifiant ne se resout pas : c'est le signal que
      l'EPIC #14407 route vers #11168.
    """
    enrichies: list[dict] = []
    for ligne in lignes:
        type_id = ligne["type_id"]
        identifiant = ligne["id"]
        if type_id == "arxiv":
            fiche = resolus_arxiv.get(identifiant)
            if fiche is None:
                fiche = resolus_arxiv.get(cle_arxiv(identifiant))
        else:
            fiche = resolus_dois.get(_nettoyer_doi(identifiant))
        copie = dict(ligne)
        copie["auteur"] = fiche["auteur"] if fiche else ""
        copie["titre"] = fiche["titre"] if fiche else ""
        copie["annee"] = fiche["annee"] if fiche else ""
        copie["revue"] = fiche.get("revue", "") if fiche else ""
        copie["doi_publie"] = fiche.get("doi_publie", "") if fiche else ""
        copie["source_api"] = fiche.get("source_api", "") if fiche else ""
        if ligne["statut"] == "DETENU_CATALOGUE":
            copie["statut"] = "DETENU"
            copie["preuve"] = "CATALOGUE_ID"
            copie["confiance"] = "HAUTE"
        elif fiche is None:
            copie["statut"] = "NON_RESOLU"
            copie["preuve"] = "API_SANS_REPONSE"
            copie["confiance"] = "FAIBLE"
        else:
            rapproche = _rapprocher_titre(fiche["titre"], inventaire)
            if rapproche is not None:
                copie["statut"] = "DETENU"
                copie["preuve"] = rapproche["preuve"]
                copie["confiance"] = ("HAUTE" if rapproche["preuve"] == "TITRE_EXACT"
                                      else "MOYENNE")
                if not copie["chemin_gisement"]:
                    copie["chemin_gisement"] = rapproche["fiche"]["chemin"]
            else:
                copie["statut"] = "ABSENT"
                copie["preuve"] = "RESOLU_NON_DETENU"
                copie["confiance"] = "MOYENNE"
        enrichies.append(copie)
    return enrichies


def preparer_table_csv(lignes: list[dict]) -> tuple[list[str], list[dict]]:
    """Colonnes et lignes de la table du gisement au format des tables A1.

    Coeur PUR de `_ecrire_table_csv` : le gisement a un format de table A1
    deja etabli par les tranches par famille (`id,verdict,titre_api,
    auteurs,annee,score,...`) : la table resolue reprend ces noms de
    colonnes, pour que les deux productions soient lisibles par le meme
    lecteur. L'organe ecrit ensuite la table sur disque.
    """
    colonnes = ["type_id", "id", "statut", "chemin_gisement",
                "source_extraction", "confiance_catalogue", "nb_fichiers",
                "nb_occurrences", "formes", "exemple_fichier",
                "exemple_contexte"]
    if lignes and "auteur" in lignes[0]:
        colonnes += ["auteur", "titre", "annee", "revue", "doi_publie",
                     "source_api", "preuve", "confiance"]
    table = []
    for ligne in lignes:
        copie = dict(ligne)
        copie["verdict"] = copie.get("statut", "")
        copie["titre_api"] = copie.get("titre", "")
        copie["auteurs"] = copie.get("auteur", "")
        copie["citations"] = copie.get("nb_occurrences", "")
        copie["fichiers"] = copie.get("exemple_fichier", "")
        copie["score"] = copie.get("confiance", "")
        table.append(copie)
    exclues = ("id", "statut", "titre", "auteur", "annee", "nb_occurrences",
               "exemple_fichier", "confiance_catalogue")
    colonnes_compatibles = ["id", "verdict", "titre_api", "auteurs", "annee",
                            "score", "source_verdict", "chemin_gisement",
                            "candidat_flux1", "citations", "fichiers"]
    colonnes_compatibles += [c for c in colonnes if c not in exclues]
    return colonnes_compatibles, table


def avertir_si_catalogues_vides(catalogues: list[Path], index: dict,
                                source: str) -> str:
    """Alerte quand le verdict `ABSENT` ne mesure plus rien.

    Le verdict `absent_catalogue` signifie « l'identifiant ne figure dans
    aucun catalogue charge ». Si **aucun catalogue n'est charge**, ce verdict
    ne mesure plus la detention : il mesure l'absence de catalogue, et la
    table sort 100 % `ABSENT` — la meme sortie qu'un gisement completement
    vide. C'est un organe qui ne voit rien qui rend un vert qui ne mesure
    rien.

    Mesure fondatrice (2026-11-14, review Hermes sur #26493) : le defaut
    `--travaux` est un chemin **Windows** (`G:/...`). Sur un siege sans ce
    montage, le dossier est absent, la liste des catalogues est vide, et la
    table produite est silencieusement 100 % `ABSENT_CATALOGUE`. Le defaut
    est documente dans le docstring, mais un document ne se voit pas : seul
    un avertissement sur stderr se voit.

    Retourne le texte d'avertissement (vide s'il n'y a rien a dire), pour
    que l'appelant l'ecrive sur stderr et que le test puisse l'examiner.
    """
    if not catalogues:
        return ("AVERTISSEMENT : aucun catalogue A5 charge (source : %s). Le "
                "verdict « absent_catalogue » ne mesure alors rien : il "
                "signifie « aucun document trouve dans un catalogue vide ». "
                "Passer --catalogue <fichier> ou --travaux <dossier> avant "
                "de lire la table." % source)
    if not index:
        return ("AVERTISSEMENT : %d catalogue(s) charge(s) (%s), mais aucun "
                "identifiant indexe. Le verdict « absent_catalogue » ne "
                "mesure rien : verifier le format des fichiers charges."
                % (len(catalogues), ", ".join(c.name for c in catalogues)))
    return ""
