#!/usr/bin/env python3
"""Census de la population de citations du dépôt, et table du gisement citée par chemin.

Taches A1 / A5 de l'umbrella #14407 (« alimenter le gisement canonique »).

Ce que l'instrument corrige
---------------------------
Le census de référence de l'EPIC (#14407, 2026-09-03) ne capturait qu'une
**forme** d'identifiant : l'URL ``arxiv.org/abs/NNNN.NNNNN``. La forme
**tampon** ``arXiv:NNNN.NNNNN`` — celle qu'emploie la majorité des carnets —
passait au travers. Mesure sur ``origin/main`` (2026-11-14, commit
``649647421806a``), sur le **même périmètre** que l'organe — les quatre
surfaces ``.ipynb .md .py .cs``, répertoires hors périmètre exclus :

| forme capturée | identifiants arXiv distincts |
|---|---:|
| URL seule (``ARXIV_URL_RE``, le motif de cet organe) | 175 |
| tampon seule | 321 |
| legacy seule | 9 |
| **union des trois** | **352** |

Le census de référence sous-compte donc la moitié de la population citée : il
ne voit aucun des identifiants que les carnets citent sous forme tampon.
L'union des formes n'est pas un détail de forme : c'est la population réelle
que A1 doit résoudre.

Le compte de la forme URL dépend de la convention de motif, et il faut la
nommer pour que le chiffre soit comparable. Au périmètre de cet organe
(``tests/`` exclu, comme partout ici), ``abs`` seul rend **172**, l'alternance
``abs|pdf`` (la commande de l'EPIC) rend **174**, et ``abs|pdf|html|format`` —
le motif de cet organe, ``ARXIV_URL_RE`` — rend **175**. Réintégrer les
fixtures de ``tests/`` donne 173, 175 et 176 : l'écart entre les deux séries
est une convention de périmètre, et l'écart à l'intérieur d'une série une
convention de motif — dans les deux cas, pas un désaccord sur la population.

La forme **nue** (``NNNN.NNNNN`` sans marqueur) est, elle, exclue par
défaut : elle sur-compte massivement (mesuré par une tranche de la famille
IIT : 105 faux positifs sur le seul dossier IIT). Elle reste accessible par
``--nu-arxiv`` pour un diagnostic.

Ce que l'instrument rend
-------------------------
1. Le **census** de la population citée (arXiv + DOI), avec pour chaque
   identifiant ses fichiers, ses occurrences et les formes sous lesquelles il
   est cité.
2. La **table du gisement citée par chemin** : la jointure entre ce census et
   le catalogue A5 (``IDENTIFIANTS-catalogue-*.csv``), qui relie chaque
   identifiant cité au chemin canonique du document détenu. C'est la
   question « l'avons-nous déjà ? », rendue lisible ligne par ligne.
3. Sur demande (``--resoudre``), la **résolution** de chaque identifiant en
   ``(auteur, titre, année)`` — l'API arXiv pour les identifiants arXiv,
   l'API Crossref pour les DOI — puis le verdict de détention
   ``DETENU`` / ``ABSENT`` / ``NON_RESOLU``. C'est le critère **A1** de
   l'EPIC : « les 235 identifiants résolus en (auteur, titre, année), verdict
   DETENU / ABSENT / NON_RESOLU par référence ».

L'API arXiv rend en plus le **DOI de la version publiée** de chaque preprint :
c'est le crosswalk arXiv <-> DOI qui manquait au catalogue A5 (#21631).

Aucune publication n'est lue ni copiée ici : le catalogue est un CSV de
chemins. Aucun fichier du dépôt n'est modifié.

Usage :
    python scripts/bibliography/scan_cited_identifiers.py --root . --json rapport.json
    python scripts/bibliography/scan_cited_identifiers.py --csv table.csv
    python scripts/bibliography/scan_cited_identifiers.py --catalogue "G:/.../IDENTIFIANTS-catalogue-2026-10-25.csv"
    python scripts/bibliography/scan_cited_identifiers.py --resoudre --cache cache.json --csv table.csv

Options :
    --root PATH            Racine du dépôt à balayer (defaut : la racine du dépôt)
    --csv PATH             Table du gisement citée par chemin (sortie CSV)
    --json PATH            Rapport de census (sortie JSON)
    --catalogue PATH       Catalogue A5 a joindre (repetable ; defaut : tous les
                           IDENTIFIANTS-catalogue-*.csv du dossier de travail)
    --travaux PATH         Dossier de travail du gisement (defaut :
                           G:/Mon Drive/MyIA/IA/Bibliographie-travaux)
    --surfaces LIST        Extensions balayees (defaut : .ipynb,.md,.py,.cs)
    --nu-arxiv             Capturer aussi la forme nue (hors registre, par defaut)
    --inclure-archives     Ne pas exclure les repertoires `_archives`
    --resoudre             Resoudre chaque identifiant et statuer la detention
    --gisement PATH        Racine du gisement canonique (defaut :
                           G:/Mon Drive/MyIA/IA/Bibliographie IA)
    --cache PATH           Cache JSON des metadonnees resolues
    --sans-reseau          N'appeler aucune API (cache seul)
"""


from __future__ import annotations

import argparse
import csv
import json
import os
import shutil
import sys
import tempfile
import time
import urllib.parse
import urllib.request
from pathlib import Path

# La couche PURE d'ANALYSE des identifiants cites (#26364, tranche T7) : elle
# recoit du texte ou des structures deja lues et rend des structures, sans
# disque, sans reseau, sans horloge, sans journal. L'organe MESURE, le module
# DECIDE ; ses noms sont importes ici pour que l'espace de noms de l'organe
# reste le meme (memes constantes, memes fonctions, memes sorties).
from cited_identifiers_analyse import (
    ARXIV_LEGACY_RE,
    ARXIV_NU_RE,
    ARXIV_TAMPON_RE,
    ARXIV_URL_RE,
    DOI_MARQUE_RE,
    DOI_NU_RE,
    RAYON_CONTEXTE,
    Entree,
    Occurrence,
    _ancrer,
    _contexte,
    _doi_valide,
    _identifiant_valide,
    _nettoyer_doi,
    _parser_arxiv,
    _rapprocher_titre,
    _titre_du_fichier,
    avertir_si_catalogues_vides,
    cle_arxiv,
    extraire,
    fiche_crossref_depuis_json,
    fiche_datacite_depuis_json,
    normaliser_arxiv,
    normaliser_texte,
    preparer_table_csv,
    statuts_resolus,
    table_du_gisement,
)


#: Repertoires hors perimetre : dependances, artefacts et sous-modules.
#: Meme liste que le detecteur de `scripts/check_arxiv_attributions.py`, pour
#: que les deux instruments mesurent la meme surface.
EXCLUS_DIRS = frozenset({
    ".git", ".lake", "node_modules", ".ipynb_checkpoints",
    "_archives", "foundry-lib", ".tmp", "scratchpad",
    # Les fixtures de tests portent des identifiants synthetiques
    # (`9999.99999`, `8888.88888`) : ce ne sont pas des citations, et les
    # compter gonflerait la population de references a resoudre.
    "tests",
})

#: Extensions balayees par defaut : la surface de citation du depot telle que
#: l'EPIC la decrit (`*.ipynb`, `*.md`, `*.py`, `*.cs`).
SURFACES_DEFAUT = (".ipynb", ".md", ".py", ".cs")


def texte_notebook(chemin: Path) -> str:
    """Texte utile d'un notebook : sources des cellules + sorties textuelles.

    Les images (base64) sont ignorees : elles ne portent pas de citation et
    leur volume dominerait le balayage.
    """
    try:
        donnees = json.loads(chemin.read_text(encoding="utf-8", errors="replace"))
    except (OSError, ValueError):
        return ""
    morceaux: list[str] = []
    for cellule in donnees.get("cells", []):
        source = cellule.get("source", "")
        morceaux.append("".join(source) if isinstance(source, list) else str(source))
        for sortie in cellule.get("outputs", []):
            texte = sortie.get("text", "")
            if isinstance(texte, list):
                morceaux.append("".join(texte))
            data = sortie.get("data", {}) or {}
            for cle in ("text/plain", "text/html", "text/markdown"):
                valeur = data.get(cle, "")
                if isinstance(valeur, list):
                    morceaux.append("".join(valeur))
                elif isinstance(valeur, str):
                    morceaux.append(valeur)
    return "\n".join(morceaux)


def fichiers_a_balayer(root: Path, surfaces: tuple[str, ...],
                       inclure_archives: bool) -> list[Path]:
    """Fichiers du perimetre, dans un ordre stable."""
    exclus = set(EXCLUS_DIRS)
    if inclure_archives:
        exclus = exclus - {"_archives"}
    out: list[Path] = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in exclus)
        for nom in sorted(filenames):
            if Path(nom).suffix.lower() in surfaces:
                out.append(Path(dirpath) / nom)
    return out


def census(root: Path, surfaces: tuple[str, ...] = SURFACES_DEFAUT,
           inclure_archives: bool = False, nu_arxiv: bool = False) -> dict:
    """Census de la population citee.

    Rend un dictionnaire `{cle: Entree}` où la cle est `(type_id, identifiant)`.
    """
    entrees: dict[tuple[str, str], Entree] = {}
    for chemin in fichiers_a_balayer(root, surfaces, inclure_archives):
        if chemin.suffix.lower() == ".ipynb":
            texte = texte_notebook(chemin)
        else:
            try:
                texte = chemin.read_text(encoding="utf-8", errors="replace")
            except OSError:
                continue
        if not texte:
            continue
        relatif = chemin.relative_to(root).as_posix()
        for occurrence in extraire(texte, relatif, nu_arxiv=nu_arxiv):
            identifiant = (normaliser_arxiv(occurrence.identifiant)
                           if occurrence.type_id == "arxiv"
                           else occurrence.identifiant)
            cle = (occurrence.type_id, identifiant)
            entree = entrees.get(cle)
            if entree is None:
                entree = Entree(type_id=occurrence.type_id, identifiant=identifiant)
                entrees[cle] = entree
            entree.formes.add(occurrence.forme)
            entree.fichiers.add(occurrence.fichier)
            entree.occurrences += 1
            if not entree.exemple_fichier:
                entree.exemple_fichier = occurrence.fichier
                entree.exemple_contexte = occurrence.contexte
    return entrees


def charger_catalogue(chemins: list[Path]) -> tuple[dict[tuple[str, str], dict], list[dict], list[dict]]:
    """Charge un ou plusieurs catalogues A5.

    Rend `(index, lignes_reparees, lignes_malformees)`. Une ligne malformee
    est un enregistrement dont on ne retrouve ni le type d'identifiant ni
    l'identifiant : elle signale un defaut de saisie, pas une donnee
    exploitable.
    """
    index: dict[tuple[str, str], dict] = {}
    repares: list[dict] = []
    malformees: list[dict] = []
    for chemin in chemins:
        try:
            with chemin.open("r", encoding="utf-8-sig", newline="") as f:
                lecteur = csv.reader(f)
                next(lecteur, [])
                for numero, champs in enumerate(lecteur, start=2):
                    if not champs or not any(c.strip() for c in champs):
                        continue
                    enregistrement = _ancrer(champs)
                    if enregistrement is None:
                        malformees.append({"fichier": chemin.name, "ligne": numero,
                                           "type_id": "", "id": ""})
                        continue
                    if enregistrement["repare"]:
                        repares.append({"fichier": chemin.name, "ligne": numero,
                                        "id": enregistrement["id"],
                                        "type_id": enregistrement["type_id"]})
                    type_id = enregistrement["type_id"]
                    identifiant = enregistrement["id"]
                    cle = (type_id, identifiant.lower())
                    if cle not in index:
                        index[cle] = {"chemin_gisement": enregistrement["chemin_gisement"],
                                       "source_extraction": enregistrement["source_extraction"],
                                       "confiance": enregistrement["confiance"],
                                       "catalogue": chemin.name}
        except OSError:
            continue
    return index, repares, malformees


# ---------------------------------------------------------------------------
# Etape de resolution : (auteur, titre, annee) par identifiant cite
# ---------------------------------------------------------------------------

GISEMENT = "G:/Mon Drive/MyIA/IA/Bibliographie IA"

ARXIV_API = "https://export.arxiv.org/api/query?id_list={ids}&max_results={n}"
CROSSREF_API = "https://api.crossref.org/works/{doi}"
#: Repli DataCite : Crossref ne couvre ni Zenodo, ni DBLP, ni Dagstuhl, ni
#: Dataverse. Mesure du 2026-11-14 : 12 des 46 DOI declares `NON_RESOLU` par
#: Crossref se resolvent chez DataCite -- les declarer non resolus aurait
#: route a #11168 des references parfaitement valides.
DATACITE_API = "https://api.datacite.org/dois/{doi}"

#:/arXiv demande au plus une requete toutes les trois secondes.
PAUSE_ARXIV_S = 3.0

#: Taille d'un lot d'identifiants arXiv dans une requete.
LOT_ARXIV = 100




def _fetcher_par_defaut(url: str) -> bytes:
    """Lecture HTTP minimale (le client est injectable pour les tests)."""
    requete = urllib.request.Request(url, headers={"User-Agent": "CoursIA-biblio/1.0"})
    with urllib.request.urlopen(requete, timeout=60) as reponse:
        return reponse.read()


def resoudre_arxiv(identifiants: list[str], fetcher=None,
                   pause: float = PAUSE_ARXIV_S) -> dict[str, dict]:
    """Resout des identifiants arXiv en `(auteur, titre, annee)`.

    L'API arXiv accepte un lot d'identifiants par requete et rend, pour
    chaque entree, le titre, les auteurs, l'annee de publication et -- ce que
    le catalogue A5 ne portait pas -- le **DOI de la version publiee** : c'est
    le crosswalk arXiv <-> DOI qui manquait au catalogue (#21631).

    Deux pieges mesures :

    - l'API **rejette un lot qui melange identifiants modernes et legacy**
      (`HTTP 400`) : les deux formes sont donc interrogees separement ;
    - un lot qui echoue ne doit pas condamner les identifiants qu'il porte :
      le lot est alors scinde et rejoue, et un echec unitaire laisse son
      identifiant en `NON_RESOLU` plutot que de contaminer le lot.

    Un identifiant absent de la reponse n'est pas une erreur : il est
    `NON_RESOLU` (l'API ne le connait pas).
    """
    fetcher = fetcher or _fetcher_par_defaut
    resolus: dict[str, dict] = {}
    uniques = sorted({i for i in identifiants})
    modernes = [i for i in uniques if "/" not in i]
    legacy = [i for i in uniques if "/" in i]
    for index, restants in enumerate((modernes, legacy)):
        for debut in range(0, len(restants), LOT_ARXIV):
            lot = restants[debut:debut + LOT_ARXIV]
            if debut and pause:
                time.sleep(pause)
            for identifiant, fiche in _lot_arxiv(lot, fetcher):
                resolus[identifiant] = fiche
    return resolus


def _lot_arxiv(lot: list[str], fetcher) -> list[tuple[str, dict]]:
    """Interroge un lot d'identifiants arXiv, avec repli par scission."""
    if not lot:
        return []
    url = ARXIV_API.format(ids=",".join(lot), n=len(lot))
    try:
        contenu = fetcher(url)
    except Exception:
        if len(lot) == 1:
            return []
        milieu = len(lot) // 2
        return (_lot_arxiv(lot[:milieu], fetcher)
                + _lot_arxiv(lot[milieu:], fetcher))
    return _parser_arxiv(contenu)


def resoudre_dois(identifiants: list[str], fetcher=None) -> dict[str, dict]:
    """Resout des DOI en `(auteur, titre, annee)`.

    Crossref est interroge en premier ; **DataCite est le repli** : Crossref
    ne couvre ni Zenodo, ni DBLP, ni Dagstuhl, ni Dataverse. Mesure du
    2026-11-14 : 12 des 46 DOI que Crossref ne connaisait pas se resolvent
    chez DataCite. Les declarer `NON_RESOLU` aurait route a #11168 des
    references parfaitement valides.

    Un DOI absent des deux registres est `NON_RESOLU` : c'est le signal que
    l'EPIC route vers #11168 (une reference irresolvable est un candidat
    citation fabriquee).
    """
    fetcher = fetcher or _fetcher_par_defaut
    resolus: dict[str, dict] = {}
    for identifiant in sorted({i for i in identifiants}):
        propre = _nettoyer_doi(identifiant)
        quote = urllib.parse.quote(propre, safe="")
        fiche = _fiche_crossref(fetcher, quote)
        if fiche is None:
            fiche = _fiche_datacite(fetcher, quote)
        if fiche is not None:
            resolus[propre] = fiche
    return resolus


def _fiche_crossref(fetcher, doi_quote: str) -> dict | None:
    """Fiche `(auteur, titre, annee)` depuis Crossref, ou `None`.

    L'organe MESURE (l'appel HTTP, le client est injecte pour les tests) ;
    le coeur de decision -- lecture de la reponse et choix de l'annee -- vit
    dans le module pur (`fiche_crossref_depuis_json`).
    """
    try:
        contenu = fetcher(CROSSREF_API.format(doi=doi_quote))
    except Exception:
        return None
    return fiche_crossref_depuis_json(contenu)


def _fiche_datacite(fetcher, doi_quote: str) -> dict | None:
    """Fiche `(auteur, titre, annee)` depuis DataCite, ou `None`.

    DataCite rend une structure differente de Crossref : les attributs sont
    dans `data.attributes`, les auteurs dans `creators`, l'annee de
    publication dans `published`. L'organe MESURE (l'appel HTTP) ; la
    lecture de la reponse vit dans le module pur
    (`fiche_datacite_depuis_json`).
    """
    try:
        contenu = fetcher(DATACITE_API.format(doi=doi_quote))
    except Exception:
        return None
    return fiche_datacite_depuis_json(contenu)


def inventaire_gisement(racine: Path) -> list[dict]:
    """Inventaire des documents detenus par le gisement canonique.

    Le gisement n'est visible que depuis un siege avec lecteur GDrive ; son
    absence ne doit pas faire echouer l'etape -- l'inventaire vide signifie
    alors « detention non mesurable ici », pas « rien n'est detenu ».
    """
    inventaire: list[dict] = []
    if not racine.is_dir():
        return inventaire
    for chemin in sorted(racine.rglob("*.pdf")):
        annee, auteurs, titre = _titre_du_fichier(chemin.name)
        inventaire.append({
            "chemin": chemin.as_posix(),
            "annee": annee,
            "auteurs": auteurs,
            "titre": titre,
            "cle": normaliser_texte(titre),
        })
    return inventaire


def _charger_cache(chemin: Path) -> dict:
    """Relit le cache de metadonnees (vide s'il n'existe pas)."""
    try:
        return json.loads(chemin.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def _ecrire_csv(chemin: Path, lignes: list[dict], colonnes: list[str]) -> Path:
    """Ecrit la table en CSV : ecriture locale puis copie.

    Le gisement est monte en DriveFS : une ecriture directe peut echouer
    (`OSError: [Errno 22]`) alors que l'ecriture locale, puis la copie,
    reussissent. La copie locale est conservee en cas d'echec, et son chemin
    est renvoye : la mesure n'est jamais perdue.
    """
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", newline="",
                                     suffix=".csv", delete=False) as f:
        temporaire = Path(f.name)
        redacteur = csv.DictWriter(f, fieldnames=colonnes, extrasaction="ignore")
        redacteur.writeheader()
        for ligne in lignes:
            redacteur.writerow(ligne)
    try:
        chemin.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(temporaire, chemin)
        return chemin
    except OSError as erreur:
        print("copie impossible vers %s (%s) -- copie locale : %s"
              % (chemin, erreur, temporaire))
        return temporaire


def _ecrire_table_csv(chemin: Path | None, lignes: list[dict]) -> None:
    """Ecrit la table du gisement au format des tables A1 du gisement.

    Le gisement a un format de table A1 deja etabli par les tranches par
    famille (``id,verdict,titre_api,auteurs,annee,score,...``) : la table
    resolue reprend ces noms de colonnes, pour que les deux productions
    soient lisibles par le meme lecteur. Les colonnes et les lignes sont
    construites par le module pur (`preparer_table_csv`) ; l'organe ecrit.
    """
    if chemin is None:
        return
    colonnes, table = preparer_table_csv(lignes)
    _ecrire_csv(chemin, table, colonnes)


def _ecrire_cache(chemin: Path, donnees: dict) -> None:
    """Ecrit le cache de metadonnees (hors dépôt : le cache n'est pas un livrable).

    Le cache est ecrit par fichier temporaire puis renomme : une ecriture
    directe sur un lecteur reseau (DriveFS) peut echouer en cours d'ecriture
    (`OSError: [Errno 22]`), et un cache a moitie ecrit est pire qu'un cache
    absent. Une ecriture en echec n'interrompt pas la mesure : elle est
    signalee, et la resolution est refaite au tour suivant.
    """
    try:
        chemin.parent.mkdir(parents=True, exist_ok=True)
        temporaire = chemin.with_name(chemin.name + ".tmp")
        temporaire.write_text(json.dumps(donnees, indent=1, ensure_ascii=False),
                             encoding="utf-8")
        temporaire.replace(chemin)
    except OSError as erreur:
        print("ecriture impossible vers %s (%s)" % (chemin, erreur))


def _racine_depot() -> Path:
    """Racine du depot (deux niveaux au-dessus de `scripts/bibliography/`)."""
    return Path(__file__).resolve().parent.parent.parent


def _catalogues_par_defaut(travaux: Path) -> list[Path]:
    """Tous les catalogues A5 presents dans le dossier de travail."""
    if not travaux.is_dir():
        return []
    return sorted(travaux.glob("IDENTIFIANTS-catalogue-*.csv"))


def _appliquer_resolution(lignes: list[dict], args) -> list[dict]:
    """Resout les identifiants de la table et statue leur detention.

    Le cache est relu d'abord : une resolution deja faite n'est pas refaite,
    et une execution interrompue ne perd pas le travail deja mesure.
    """
    cache = _charger_cache(Path(args.cache)) if args.cache else {}
    ids_arxiv = sorted({l["id"] for l in lignes if l["type_id"] == "arxiv"})
    ids_doi = sorted({l["id"] for l in lignes if l["type_id"] == "doi"})
    resolus_arxiv = dict(cache.get("arxiv", {}))
    resolus_dois = dict(cache.get("doi", {}))
    if not args.sans_reseau:
        manquants_arxiv = [i for i in ids_arxiv if i not in resolus_arxiv]
        if manquants_arxiv:
            resolus_arxiv.update(resoudre_arxiv(manquants_arxiv))
        manquants_doi = [i for i in ids_doi if i.lower() not in resolus_dois]
        if manquants_doi:
            resolus_dois.update(resoudre_dois(manquants_doi))
        if args.cache:
            _ecrire_cache(Path(args.cache), {"arxiv": resolus_arxiv,
                                             "doi": resolus_dois})
    inventaire = inventaire_gisement(Path(args.gisement))
    return statuts_resolus(lignes, resolus_arxiv, resolus_dois, inventaire)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--root", default=str(_racine_depot()))
    parser.add_argument("--csv", dest="sortie_csv")
    parser.add_argument("--json", dest="sortie_json")
    parser.add_argument("--catalogue", action="append", default=[])
    parser.add_argument("--travaux", default="G:/Mon Drive/MyIA/IA/Bibliographie-travaux")
    parser.add_argument("--surfaces", default=",".join(SURFACES_DEFAUT))
    parser.add_argument("--nu-arxiv", action="store_true")
    parser.add_argument("--inclure-archives", action="store_true")
    parser.add_argument("--resoudre", action="store_true",
                        help="Resoudre chaque identifiant en (auteur, titre, annee)")
    parser.add_argument("--gisement", default=GISEMENT)
    parser.add_argument("--cache", default="",
                        help="Cache JSON des metadonnees resolues (relu puis ecrit)")
    parser.add_argument("--sans-reseau", action="store_true",
                        help="N'appeler aucune API : ne lire que le cache")
    parser.add_argument("--depuis-json", default="",
                        help="Reprendre la table d'un rapport JSON deja produit "
                             "(pas de balayage, pas d'API)")
    args = parser.parse_args(argv)

    root = Path(args.root).resolve()
    surfaces = tuple(s.strip() for s in args.surfaces.split(",") if s.strip())

    if args.depuis_json:
        rapport_precedent = json.loads(
            Path(args.depuis_json).read_text(encoding="utf-8"))
        lignes = rapport_precedent.get("table", [])
        if args.resoudre:
            lignes = _appliquer_resolution(lignes, args)
        _ecrire_table_csv(Path(args.sortie_csv) if args.sortie_csv else None, lignes)
        if args.sortie_json:
            _ecrire_cache(Path(args.sortie_json), {"table": lignes})
        print("table reprise : %d lignes" % len(lignes))
        return 0

    entrees = census(root, surfaces, args.inclure_archives, args.nu_arxiv)

    catalogues = [Path(p) for p in args.catalogue]
    if not catalogues:
        catalogues = _catalogues_par_defaut(Path(args.travaux))
    index, repares, malformees = charger_catalogue(catalogues)

    # Un catalogue absent ne se voit pas dans la table : la table sort 100 %
    # `ABSENT_CATALOGUE`, la meme sortie qu'un gisement vide. L'avertissement
    # est sur stderr, la ou l'operateur le voit (cf la fonction).
    source = (", ".join(args.catalogue) if args.catalogue
              else str(args.travaux))
    avertissement = avertir_si_catalogues_vides(catalogues, index, source)
    if avertissement:
        sys.stderr.write(avertissement + "\n")

    lignes = table_du_gisement(entrees, index)

    if args.resoudre:
        lignes = _appliquer_resolution(lignes, args)

    arxiv = [e for (t, _), e in entrees.items() if t == "arxiv"]
    doi = [e for (t, _), e in entrees.items() if t == "doi"]
    formes: dict[str, int] = {}
    for entree in entrees.values():
        for forme in entree.formes:
            formes[forme] = formes.get(forme, 0) + 1
    tenus = [l for l in lignes if l["statut"].startswith("DETENU")]
    absents = [l for l in lignes if l["statut"].startswith("ABSENT")]
    non_resolus = [l for l in lignes if l["statut"] == "NON_RESOLU"]

    rapport = {
        "racine": str(root),
        "surfaces": list(surfaces),
        "fichiers_balayes": len(set().union(*[e.fichiers for e in entrees.values()])
                                ) if entrees else 0,
        "identifiants_total": len(entrees),
        "arxiv_total": len(arxiv),
        "doi_total": len(doi),
        "formes": formes,
        "detenu_catalogue": len(tenus),
        "absent_catalogue": len(absents),
        "non_resolu": len(non_resolus),
        "catalogues": [c.name for c in catalogues],
        "avertissement": avertissement,
        "lignes_catalogue_reparees": repares,
        "lignes_catalogue_malformees": malformees,
        "table": lignes,
    }

    if args.sortie_json:
        _ecrire_cache(Path(args.sortie_json), rapport)
    if args.sortie_csv:
        _ecrire_table_csv(Path(args.sortie_csv), lignes)


    print("census : %d identifiants cites (%d arXiv, %d DOI)"
          % (len(entrees), len(arxiv), len(doi)))
    print("formes : %s" % ", ".join("%s=%d" % kv for kv in sorted(formes.items())))
    print("gisement : %d DETENU (chemin connu), %d ABSENT du catalogue"
          % (len(tenus), len(absents)))
    if avertissement:
        if catalogues:
            print("ATTENTION : %d catalogue(s) charge(s) mais aucun identifiant "
                  "indexe — le verdict ABSENT ne mesure rien (voir stderr)"
                  % len(catalogues))
        else:
            print("ATTENTION : aucun catalogue charge — le verdict ABSENT ne "
                  "mesure rien (voir stderr)")
    if args.resoudre:
        print("resolution : %d DETENU, %d ABSENT, %d NON_RESOLU"
              % (len(tenus), len(absents), len(non_resolus)))
    if malformees:
        print("lignes de catalogue malformees : %d" % len(malformees))
    if repares:
        print("lignes de catalogue reparees (virgule non quotee) : %d" % len(repares))
    return 0


if __name__ == "__main__":
    sys.exit(main())
