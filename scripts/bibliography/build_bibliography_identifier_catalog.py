"""Construit le catalogue identifiant <-> chemin canonique du gisement bibliographique.

Tache A5 de l'umbrella #14407 (flux 2) : l'index par identifiant qui manque.
Les CSVs de resolution A1 (arXiv, DOI) portent une colonne `chemin_gisement`
remplie a la main ; ce catalogue la rend mecanisable en associant chaque
identifiant detecte dans le gisement a son chemin canonique.

Deux sources d'extraction par PDF, par confiance decroissante :
  1. le **nom de fichier** (confiance elevee : nommage curate par nous-memes) ;
  2. la **premiere page** (tampon `arXiv:####.#####` des preprints, DOI de
     l'editeur), avec retente apres copie locale si le client Google Drive
     sert le fichier en streaming non hydrate (pattern herite de
     `check_bibliography_pdf_integrity.py`).

Une **troisieme source** : le **crosswalk A1**. Quand le gisement detient la
*version publiee* d'un preprint, ni le nom de fichier ni la premiere page ne
portent l'identifiant arXiv cite par la serie -- le PDF ne porte que le DOI.
Les CSVs de resolution A1 portent alors la colonne `chemin_gisement` : c'est
l'autorite qui relie l'identifiant au fichier. Sans ce crosswalk, le controle
« l'avons-nous deja ? » echoue sur ces cas et l'acquisition fabrique un
doublon (cas mesure : `2401.05375`).

Aucun fichier du gisement n'est modifie : le catalogue est un CSV additif,
date, ecrit **hors du gisement** -- par defaut dans le dossier des travaux,
frere du gisement (`Bibliographie-travaux/`). La racine du gisement ne porte
que des publications : un fichier de travail ecrit dedans la salit (regle
`bibliography-hygiene.md`).

Usage:
  python scripts/bibliography/build_bibliography_identifier_catalog.py
  python scripts/bibliography/build_bibliography_identifier_catalog.py --root "G:/Mon Drive/MyIA/IA/Bibliographie IA" --out catalogue.csv
  python scripts/bibliography/build_bibliography_identifier_catalog.py --a1-csv arXiv-A1-resolution.csv --a1-csv DOI-A1-resolution.csv
  python scripts/bibliography/build_bibliography_identifier_catalog.py --catalogue-entrant IDENTIFIANTS-catalogue-2026-10-14.csv --a1-csv arXiv-A1-resolution.csv

Options:
  --root PATH        Racine du gisement (defaut G:/Mon Drive/MyIA/IA/Bibliographie IA)
  --out PATH         CSV de sortie (defaut <travaux>/IDENTIFIANTS-catalogue-YYYY-MM-DD.csv,
                     ou <travaux> = G:/Mon Drive/MyIA/IA/Bibliographie-travaux)
  --pages N          Nombre de premieres pages lues par PDF (defaut 2 : couverture + page de titre)
  --max-seconds S    Budget global ; arret propre entre deux fichiers (defaut 600)
  --a1-csv PATH      CSV A1 a joindre ; rend pour chaque identifiant son verdict A1
                     et le chemin resolu par le catalogue (repeter pour plusieurs CSVs)
  --catalogue-entrant PATH  Catalogue existant a recharger au lieu de rescanner
                     le gisement (le crosswalk A1 y est applique)
  --json PATH        Rapport structure optionnel

Limite connue : pas de delai par fichier (heritage du script d'integrite) ;
une lecture bloquee par Drive immobilise le parcours jusqu'au budget global.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import random
import re
import shutil
import sys
import tempfile
import time
from datetime import date
from pathlib import Path

DEFAULT_ROOT = "G:/Mon Drive/MyIA/IA/Bibliographie IA"

#: Nom du dossier des fichiers de travail, FRERE du gisement. La racine du
#: gisement ne porte que des publications : un catalogue d'identifiants est un
#: fichier de travail, il vit donc a cote, jamais dedans.
NOM_TRAVAUX = "Bibliographie-travaux"

#: Source d'extraction du crosswalk A1 : l'identifiant ne vient ni du nom de
#: fichier ni de la premiere page, mais de la **resolution A1** qui relie
#: l'identifiant cite au fichier canonique (version publiee sans identifiant).
SOURCE_CROSSWALK = "crosswalk_a1"

#: Source d'extraction « nom de fichier » : la seule dont la forme du DOI peut
#: etre alteree par le nommage maison (voir `_cle_identifiant`).
SOURCE_NOM_FICHIER = "nom_fichier"

CONTEXTE_MAX = 120

# Nom de fichier : motif nu tolere (nommage curate par nos soins).
ARXIV_BARE_RE = re.compile(r"\b(\d{4}\.\d{4,5})(?:v\d+)?\b")
DOI_BARE_RE = re.compile(r"\b(10\.\d{4,9}/[^\s\"'<>,;]+)", re.IGNORECASE)
#: Le nommage maison remplace le `/` du DOI par un `_` (le slash est interdit
#: dans un nom de fichier) : `DOI 10.1007_s10441-020-09400-0`. Mesure #22537 :
#: cette forme n'etait couverte ni par le motif nu slash ni par la premiere
#: page (copie preprint sans tampon DOI) -- la ligne manquait au catalogue.
DOI_BARE_UNDERSCORE_RE = re.compile(r"\b(10\.\d{4,9}_[^\s\"'<>,;]+)", re.IGNORECASE)
# Premiere page : seuls les formes marquees sont de confiance elevee ; les
# matches nus restent collectes en confiance standard (bruit tolerable : la
# jointure A1 ne cherche que des identifiants deja connus).
ARXIV_STAMP_RE = re.compile(r"arXiv[ :]*(\d{4}\.\d{4,5})(?:v\d+)?", re.IGNORECASE)
DOI_MARKED_RE = re.compile(
    r"(?:doi\.org/|doi\s*[:=]\s*|DOI\s*[:=]\s*)(10\.\d{4,9}/[^\s\"'<>,;]+)",
    re.IGNORECASE)

#: Un DOI a la forme `10.<registre>/<suffixe>` ; un identifiant arXiv a la
#: forme `NNNN.NNNNN` (ou `NNNN.NNNN`).
DOI_FORME_RE = re.compile(r"^10\.\d{4,9}/\S+$", re.IGNORECASE)

#: Colonnes candidates pour l'identifiant cite, dans l'ordre de preference.
#: `doi_cite` figure ici parce que le CSV de resolution complement du
#: gisement reel (14-10) porte cette colonne -- et NON `doi` : la regle
#: fondee sur le seul nom de colonne le **sautait** silencieusement.
COLONNES_IDENTIFIANT = ("id", "doi", "doi_cite", "arxiv")


def _colonne_identifiant(champs: list[str]) -> str | None:
    """La colonne qui porte l'identifiant cite, ou ``None``.

    Le nom de colonne ne dit pas QUEL type d'identifiant il porte -- seule
    la valeur le dit. D'ou la separation : cette fonction trouve la colonne,
    ``_type_id_depuis_valeur`` dit le type.
    """
    for nom in COLONNES_IDENTIFIANT:
        if nom in champs:
            return nom
    return None


def _type_id_depuis_valeur(valeur: str) -> str:
    """Le type d'un identifiant, deduit de sa **valeur** et non du nom de sa colonne.

    Mesure sur le gisement reel (2026-10-21) : le CSV de resolution arXiv
    porte une colonne `id` (valeurs `0704.0646`), le CSV DOI du 02-10 une
    colonne `doi` (valeurs `10.1002/...`), le CSV DOI complement du 14-10 une
    colonne `doi_cite` (valeurs `10.5281/zenodo.20302944`). Une regle fondee
    sur le nom de la colonne classait le CSV DOI en `arxiv` (colonne `id`),
    et le CSV complement en `arxiv` aussi -- ses DOI n'etaient donc jamais
    reliés au gisement.
    """
    return "doi" if DOI_FORME_RE.match(valeur.strip()) else "arxiv"


def _force_utf8_streams() -> None:
    """Evite le mojibake cp1252 sur les sorties console Windows."""
    if sys.platform != "win32":
        return
    for name in ("stdout", "stderr"):
        stream = getattr(sys, name, None)
        if getattr(stream, "buffer", None) is None:
            continue
        try:
            setattr(sys, name, io.TextIOWrapper(stream.buffer, encoding="utf-8",
                                                errors="replace"))
        except Exception:
            pass


def _clean_doi(raw: str) -> str:
    """Retire la ponctuation terminale avalée par la regex (point, virgule, parenthese)."""
    return raw.rstrip(".,;)]}")


def _normaliser_doi_underscore(brut: str) -> str:
    """`10.1007_suf-fixe` -> `10.1007/suf-fixe` (forme nom de fichier).

    Seul le PREMIER underscore separe a coup sur le registre du suffixe. Les
    suivants restent tels quels : chacun peut etre un vrai `_` du DOI, ou
    remplacer un `:` ou un second `/` que le nom de fichier ne peut pas porter,
    et le nom seul ne dit pas lequel. Les comparaisons passent donc par
    `_cle_identifiant`. Le `.pdf` final du nom de fichier et la ponctuation
    enveloppante sont retires avant la normalisation.
    """
    brut = re.sub(r"\.pdf$", "", brut, flags=re.IGNORECASE)
    return re.sub(r"^(10\.\d{4,9})_", r"\1/", _clean_doi(brut), count=1)


def _cle_identifiant(type_id: str, identifiant: str) -> tuple[str, str]:
    """Cle de comparaison d'un identifiant, tolerante au nommage maison.

    Le nommage maison remplace par `_` tout caractere interdit dans un nom de
    fichier : le `/` entre registre et suffixe, mais aussi un `:` ou un second
    `/` du suffixe. Kluwer `10.1023/A:1012487302797` devient
    `10.1023_A_1012487302797`, AMS `10.1090/mcom/3134` devient
    `10.1090_mcom_3134`, alors qu'un chapitre Springer garde son vrai `_`
    (`10.1007/978-0-387-98197-0_19`). Un DOI lu dans un nom de fichier ne se
    compare donc a sa forme citee que dans l'espace du nommage, ou `/`, `:` et
    `_` du suffixe se confondent. Mesure : scan complet du gisement du
    2026-12-16, rapporte sur #30990 (Guyon 2002 non relie a sa table A3).
    """
    valeur = identifiant.strip().lower()
    if type_id != "doi" or "/" not in valeur:
        return (type_id, valeur)
    registre, suffixe = valeur.split("/", 1)
    return (type_id, registre + "/" + re.sub(r"[/:]", "_", suffixe))


def _spans_doi(texte: str) -> list[tuple[int, int]]:
    """Etendues des matches DOI (formes slash et underscore) dans ``texte``.

    Le suffixe d'un DOI peut matcher le motif arXiv nu (`frobt.2017.00060` ->
    faux `2017.00060`, mesure #22537 sur le rayon Consciousness) : un match
    arXiv INCLUS dans un match DOI est un fragment de DOI, pas un identifiant.
    """
    spans: list[tuple[int, int]] = []
    for regex in (DOI_BARE_RE, DOI_BARE_UNDERSCORE_RE):
        spans.extend(m.span() for m in regex.finditer(texte))
    return spans


def _clip(texte: str) -> str:
    """Reduit un contexte a une fenetre lisible autour du match."""
    compact = re.sub(r"\s+", " ", texte).strip()
    if len(compact) <= CONTEXTE_MAX:
        return compact
    return compact[:CONTEXTE_MAX - 3] + "..."


def extraire_du_nom(nom: str) -> list[dict]:
    """Identifiants extraits du seul nom de fichier (confiance elevee)."""
    trouves: list[dict] = []
    # DOI d'abord : leurs spans servent a ecarter les faux arXiv de suffixe.
    spans = _spans_doi(nom)
    for m in DOI_BARE_RE.finditer(nom):
        trouves.append({"type_id": "doi", "id": _clean_doi(m.group(1)),
                        "source": "nom_fichier", "confiance": "elevee",
                        "contexte": _clip(nom)})
    for m in DOI_BARE_UNDERSCORE_RE.finditer(nom):
        trouves.append({"type_id": "doi",
                        "id": _normaliser_doi_underscore(m.group(1)),
                        "source": "nom_fichier", "confiance": "elevee",
                        "contexte": _clip(nom)})
    for m in ARXIV_BARE_RE.finditer(nom):
        if any(m.start() >= debut and m.end() <= fin for debut, fin in spans):
            continue
        trouves.append({"type_id": "arxiv", "id": m.group(1),
                        "source": "nom_fichier", "confiance": "elevee",
                        "contexte": _clip(nom)})
    return trouves


def extraire_du_texte(texte: str) -> list[dict]:
    """Identifiants extraits du texte des premieres pages.

    Les formes marquees (`arXiv:`, `doi.org/`) sont elevees ; les formes nues
    sont standard : un numero de rapport interne peut matcher le motif arXiv nu.
    """
    trouves: list[dict] = []
    vus: set[tuple[str, str, str]] = set()

    def ajouter(type_id: str, identifiant: str, confiance: str, fenetre: str) -> None:
        cle = (type_id, identifiant, confiance)
        if cle not in vus:
            vus.add(cle)
            trouves.append({"type_id": type_id, "id": identifiant,
                            "source": "premiere_page", "confiance": confiance,
                            "contexte": _clip(fenetre)})

    for m in ARXIV_STAMP_RE.finditer(texte):
        debut = max(0, m.start() - 40)
        ajouter("arxiv", m.group(1), "elevee", texte[debut:m.end() + 40])
    for m in DOI_MARKED_RE.finditer(texte):
        debut = max(0, m.start() - 40)
        ajouter("doi", _clean_doi(m.group(1)), "elevee", texte[debut:m.end() + 40])
    # Un arXiv nu inclus dans un DOI est un fragment de suffixe, pas un
    # identifiant (mesure #22537 : `frobt.2017.00060` -> faux `2017.00060`).
    spans = _spans_doi(texte)
    for m in ARXIV_BARE_RE.finditer(texte):
        if any(m.start() >= debut_d and m.end() <= fin_d for debut_d, fin_d in spans):
            continue
        debut = max(0, m.start() - 40)
        ajouter("arxiv", m.group(1), "standard", texte[debut:m.end() + 40])
    for m in DOI_BARE_RE.finditer(texte):
        debut = max(0, m.start() - 40)
        ajouter("doi", _clean_doi(m.group(1)), "standard", texte[debut:m.end() + 40])
    return trouves


def lire_premieres_pages(path: Path, nb_pages: int,
                         hydrate_dir: Path | None = None) -> tuple[str | None, str]:
    """Texte concatene des N premieres pages ; retente apres copie locale.

    Renvoie `(texte, message_erreur)` ; texte None = illisible (streaming ou
    corrompu), le message distingue la premiere cause rencontree.
    """

    def _tenter(cible: Path) -> tuple[str | None, str]:
        try:
            from pypdf import PdfReader
        except ImportError:  # pragma: no cover - dependance d'environnement
            raise SystemExit("ERREUR: pypdf manquant. Installer via `pip install pypdf`.")
        try:
            reader = PdfReader(str(cible))
            morceaux = []
            for page in reader.pages[:nb_pages]:
                try:
                    morceaux.append(page.extract_text() or "")
                except Exception:
                    continue
            return "\n".join(morceaux), ""
        except Exception as exc:
            return None, "%s: %s" % (type(exc).__name__, str(exc)[:160])

    texte, err = _tenter(path)
    if texte is not None:
        return texte, ""

    if hydrate_dir is not None:
        try:
            hydrate_dir.mkdir(parents=True, exist_ok=True)
            local = hydrate_dir / ("hydrate-%d.pdf" % random.getrandbits(48))
            shutil.copy2(str(path), str(local))
            texte2, _ = _tenter(local)
            try:
                local.unlink()
            except OSError:
                pass
            if texte2 is not None:
                return texte2, ""
        except Exception as exc:  # copie impossible : on garde la premiere erreur
            err = "%s | copie locale: %s" % (err, type(exc).__name__)

    return None, err


def construire_catalogue(root: Path, nb_pages: int, budget: float,
                         quiet: bool = False) -> dict:
    """Parcourt le gisement et rend le catalogue + le rapport de parcours."""
    pdfs = sorted(p for p in root.rglob("*.pdf") if p.is_file())
    lignes: list[dict] = []
    illisibles: list[dict] = []
    debut = time.time()
    avec_id = 0

    with tempfile.TemporaryDirectory(prefix="biblio-catalogue-") as tmp:
        hydrate_dir = Path(tmp)
        for idx, pdf in enumerate(pdfs, 1):
            if time.time() - debut > budget:
                sys.stderr.write("Budget %.0fs consomme apres %d/%d fichiers ; "
                                 "arret propre.\n" % (budget, idx - 1, len(pdfs)))
                break
            rel = pdf.relative_to(root).as_posix()
            avant = len(lignes)
            lignes.extend({"chemin_gisement": rel, **t}
                          for t in extraire_du_nom(pdf.stem))

            texte, err = lire_premieres_pages(pdf, nb_pages, hydrate_dir)
            if texte is None:
                illisibles.append({"chemin_gisement": rel, "erreur": err})
            else:
                lignes.extend({"chemin_gisement": rel, **t}
                              for t in extraire_du_texte(texte))
            if len(lignes) > avant:
                avec_id += 1
            if not quiet and idx % 50 == 0:
                sys.stderr.write("  ... %d/%d fichiers, %d entrees\n"
                                 % (idx, len(pdfs), len(lignes)))

    # Deduplication : un meme identifiant peut venir du nom ET de la page de
    # titre du meme fichier ; on garde la meilleure confiance puis la source.
    ordre = {"elevee": 0, "standard": 1}
    meilleures: dict[tuple[str, str, str], dict] = {}
    for ligne in lignes:
        cle = (ligne["chemin_gisement"], ligne["type_id"], ligne["id"].lower())
        courante = meilleures.get(cle)
        if courante is None or (ordre[ligne["confiance"]], ligne["source"]) < \
                (ordre[courante["confiance"]], courante["source"]):
            meilleures[cle] = ligne
    catalogue = sorted(meilleures.values(),
                       key=lambda l: (l["chemin_gisement"], l["type_id"], l["id"]))

    ids_uniques = {(l["type_id"], l["id"].lower()) for l in catalogue}
    rapport = {
        "gisement": str(root),
        "pdfs_vus": len(pdfs),
        "pdfs_avec_identifiant": avec_id,
        "entrees_catalogue": len(catalogue),
        "identifiants_distincts": len(ids_uniques),
        "par_type": {t: sum(1 for i in ids_uniques if i[0] == t)
                     for t in ("arxiv", "doi")},
        "par_source": {s: sum(1 for l in catalogue if l["source"] == s)
                       for s in ("nom_fichier", "premiere_page")},
        "illisibles": illisibles,
        "duree_s": round(time.time() - debut, 1),
    }
    return {"catalogue": catalogue, "rapport": rapport}


def joindre_a1(catalogue: list[dict], chemins_csv: list[str]) -> dict:
    """Jointure mecanisante : chaque identifiant A1 retrouve-t-il son chemin ?

    Rend par CSV : total, resolus (et par confiance), non resolus. C'est la
    preuve qu'A1 devient mecanisable : la colonne `chemin_gisement` des CSVs
    de resolution se remplit desormais par lookup dans ce catalogue.
    """
    index: dict[tuple[str, str], dict] = {}
    for ligne in catalogue:
        cle = _cle_identifiant(ligne["type_id"], ligne["id"])
        courante = index.get(cle)
        if courante is None or ligne["confiance"] == "elevee":
            index[cle] = ligne

    resultats = []
    for chemin in chemins_csv:
        # utf-8-sig : les CSVs A1 du gisement portent un BOM (excel-friendly),
        # qui sinon degenere la premiere colonne en «﻿id».
        with open(chemin, newline="", encoding="utf-8-sig") as fh:
            lecteur = csv.DictReader(fh)
            colonne_id = _colonne_identifiant(lecteur.fieldnames or [])
            if colonne_id is None:
                resultats.append({"csv": chemin, "erreur": "colonne id/doi absente"})
                continue
            total = resolus = 0
            verdicts: dict[str, int] = {}
            for ligne in lecteur:
                identifiant = (ligne.get(colonne_id) or "").strip()
                if not identifiant:
                    continue
                total += 1
                type_id = _type_id_depuis_valeur(identifiant)
                hit = index.get(_cle_identifiant(type_id, identifiant))
                if hit is not None:
                    resolus += 1
                    verdicts[hit["confiance"]] = verdicts.get(hit["confiance"], 0) + 1
            resultats.append({"csv": Path(chemin).name, "total": total,
                              "resolus": resolus, "par_confiance": verdicts,
                              "non_resolus": total - resolus})
    return {"a1": resultats}


def _normaliser_chemin(chemin: str) -> str:
    """Chemin de gisement en forme posix relative.

    Les CSVs de resolution A1 melangent les separateurs (``Automata\\2025 - ...``
    et ``Automata/2025 - ...``) ; le catalogue, lui, est en posix.
    """
    texte = (chemin or "").strip().replace("\\", "/")
    while texte.startswith("./"):
        texte = texte[2:]
    return texte


def appliquer_crosswalk_a1(catalogue: list[dict], chemins_csv: list[str],
                           root: Path) -> dict:
    """Applique le crosswalk A1 : un identifiant cite -> le chemin canonique.

    Les CSVs de resolution A1 portent une colonne ``chemin_gisement`` : c'est
    l'autorite humaine qui relie un identifiant a un fichier du gisement quand
    la **version publiee** ne porte ni l'identifiant dans son nom ni sur sa
    premiere page (cas mesure : ``2401.05375`` -> Adaptive Behavior 2025,
    ou le PDF ne porte que le DOI). Sans ce crosswalk, le controle « l'avons-nous
    deja ? » echoue sur ces cas, et l'acquisition fabrique un doublon.

    Deux garde-fous :
    - le crosswalk n'est emis que si le fichier **existe** dans le gisement --
      on ne relie jamais un identifiant a un chemin absent ;
    - si l'identifiant est deja dans le catalogue (pour un autre chemin), on ne
      ajoute rien : deux chemins pour un identifiant, ce serait un doublon.

    La presence se teste par `_cle_identifiant`, tolerante au nommage maison.
    Quand la ligne deja presente vient du nom de fichier, pointe le meme
    fichier et porte une autre forme du DOI (`10.1023/A_1012487302797` lue dans
    le nom, `10.1023/A:1012487302797` citee par la table A1), la forme de la
    table remplace celle du nom : c'est la forme exacte. Le compteur
    `formes_corrigees` le dit.
    """
    index = {_cle_identifiant(ligne["type_id"], ligne["id"]): ligne
             for ligne in catalogue}
    stats = {"appliques": 0, "deja_presents": 0, "formes_corrigees": 0,
             "sans_fichier": 0, "sans_chemin": 0, "csv_sans_colonne": 0,
             "par_type": {}}
    for chemin_csv in chemins_csv:
        with open(chemin_csv, newline="", encoding="utf-8-sig") as fh:
            lecteur = csv.DictReader(fh)
            champs = lecteur.fieldnames or []
            colonne_id = _colonne_identifiant(champs)
            if colonne_id is None:
                # Defaut visible : un CSV sans colonne d'identifiant est
                # SAUTE, et le compteur le dit (il ne l'etait pas).
                stats["csv_sans_colonne"] += 1
                continue
            colonne_chemin = "chemin_gisement" if "chemin_gisement" in champs else None
            for ligne in lecteur:
                identifiant = (ligne.get(colonne_id) or "").strip()
                if not identifiant:
                    continue
                if colonne_chemin is None:
                    stats["sans_chemin"] += 1
                    continue
                chemin = _normaliser_chemin(ligne.get(colonne_chemin) or "")
                if not chemin:
                    stats["sans_chemin"] += 1
                    continue
                type_id = _type_id_depuis_valeur(identifiant)
                cle = _cle_identifiant(type_id, identifiant)
                presente = index.get(cle)
                if presente is not None:
                    stats["deja_presents"] += 1
                    if (presente["source"] == SOURCE_NOM_FICHIER
                            and presente["chemin_gisement"] == chemin
                            and presente["id"].lower() != identifiant.lower()):
                        presente["id"] = identifiant
                        stats["formes_corrigees"] += 1
                    continue
                if not (root / chemin).is_file():
                    stats["sans_fichier"] += 1
                    continue
                catalogue.append({
                    "chemin_gisement": chemin,
                    "type_id": type_id,
                    "id": identifiant,
                    "source": SOURCE_CROSSWALK,
                    "confiance": "elevee",
                    "contexte": "resolution A1 : identifiant cite -> chemin canonique",
                })
                index[cle] = catalogue[-1]
                stats["appliques"] += 1
                stats["par_type"][type_id] = stats["par_type"].get(type_id, 0) + 1
    return stats


def lire_catalogue(entree: Path) -> list[dict]:
    """Relit un catalogue CSV deja ecrit (cle interne ``source``)."""
    lignes: list[dict] = []
    with open(entree, newline="", encoding="utf-8-sig") as fh:
        for ligne in csv.DictReader(fh):
            lignes.append({
                "chemin_gisement": ligne["chemin_gisement"],
                "type_id": ligne["type_id"],
                "id": ligne["id"],
                "source": ligne.get("source_extraction") or "",
                "confiance": ligne.get("confiance") or "",
                "contexte": ligne.get("contexte") or "",
            })
    return lignes


def ecrire_csv(catalogue: list[dict], sortie: Path) -> None:
    sortie.parent.mkdir(parents=True, exist_ok=True)
    champs = ["chemin_gisement", "type_id", "id", "source_extraction",
              "confiance", "contexte"]
    with open(sortie, "w", newline="", encoding="utf-8") as fh:
        ecrivain = csv.DictWriter(fh, fieldnames=champs)
        ecrivain.writeheader()
        for ligne in catalogue:
            ecrivain.writerow({"chemin_gisement": ligne["chemin_gisement"],
                               "type_id": ligne["type_id"], "id": ligne["id"],
                               "source_extraction": ligne["source"],
                               "confiance": ligne["confiance"],
                               "contexte": ligne["contexte"]})


def chemin_sortie(root: Path, out: str | None = None,
                 jour: str | None = None) -> Path:
    """Chemin du catalogue identifiants.

    Par defaut il est ecrit **hors de la racine du gisement**, dans le dossier
    des travaux qui en est le frere : la racine ne porte que des publications.
    """
    if out:
        return Path(out)
    stamp = jour or date.today().isoformat()
    return root.parent / NOM_TRAVAUX / ("IDENTIFIANTS-catalogue-%s.csv" % stamp)


def main() -> int:
    _force_utf8_streams()
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=DEFAULT_ROOT, help="racine du gisement")
    ap.add_argument("--out", default=None,
                    help="CSV de sortie (defaut <frere du root>/Bibliographie-travaux/"
                         "IDENTIFIANTS-catalogue-YYYY-MM-DD.csv)")
    ap.add_argument("--pages", type=int, default=2,
                    help="premieres pages lues par PDF (defaut 2)")
    ap.add_argument("--max-seconds", type=float, default=600.0, help="budget global")
    ap.add_argument("--a1-csv", action="append", default=None,
                    help="CSV A1 a joindre (repeter pour plusieurs)")
    ap.add_argument("--catalogue-entrant", default=None,
                    help="CSV de catalogue existant a recharger au lieu de "
                         "rescanner le gisement (le crosswalk A1 est applique "
                         "a la sortie)")
    ap.add_argument("--json", default=None, help="rapport structure")
    ap.add_argument("--quiet", action="store_true", help="pas de progres")
    args = ap.parse_args()

    root = Path(args.root)
    if not root.is_dir():
        sys.stderr.write("ERREUR: racine introuvable: %s\n" % root)
        return 2

    if args.catalogue_entrant:
        catalogue = lire_catalogue(Path(args.catalogue_entrant))
        rapport = {
            "gisement": str(root),
            "catalogue_entrant": str(args.catalogue_entrant),
            "pdfs_vus": 0,
            "pdfs_avec_identifiant": 0,
            "entrees_catalogue": len(catalogue),
            "identifiants_distincts": len({(l["type_id"], l["id"].lower())
                                           for l in catalogue}),
            "par_type": {t: sum(1 for l in catalogue
                                if l["type_id"] == t) for t in ("arxiv", "doi")},
            "par_source": {s: sum(1 for l in catalogue if l["source"] == s)
                           for s in ("nom_fichier", "premiere_page", SOURCE_CROSSWALK)},
            "illisibles": [],
            "duree_s": 0.0,
        }
    else:
        res = construire_catalogue(root, args.pages, args.max_seconds, args.quiet)
        catalogue, rapport = res["catalogue"], res["rapport"]

    # Le crosswalk A1 est applique AVANT l'ecriture : le catalogue produit
    # relie alors l'identifiant cite au fichier canonique, et la jointure
    # A1 mesure ensuite le gain.
    if args.a1_csv:
        crosswalk = appliquer_crosswalk_a1(catalogue, args.a1_csv, root)
        rapport["crosswalk_a1"] = crosswalk
        rapport.setdefault("par_source", {})[SOURCE_CROSSWALK] = crosswalk["appliques"]

    sortie = chemin_sortie(root, args.out)
    ecrire_csv(catalogue, sortie)

    print("Catalogue ecrit : %s" % sortie)
    print("PDFs parcourus : %d ; avec identifiant : %d ; illisibles : %d"
          % (rapport["pdfs_vus"], rapport["pdfs_avec_identifiant"],
             len(rapport["illisibles"])))
    print("Entrees : %d ; identifiants distincts : %d (arxiv %d, doi %d)"
          % (rapport["entrees_catalogue"], rapport["identifiants_distincts"],
             rapport["par_type"]["arxiv"], rapport["par_type"]["doi"]))
    print("Sources : nom_fichier %d, premiere_page %d, %s %d ; duree %.1fs"
          % (rapport["par_source"]["nom_fichier"],
             rapport["par_source"]["premiere_page"],
             SOURCE_CROSSWALK,
             rapport["par_source"].get(SOURCE_CROSSWALK, 0),
             rapport["duree_s"]))
    for illisible in rapport["illisibles"][:10]:
        print("  ILLISIBLE : %s (%s)" % (illisible["chemin_gisement"],
                                         illisible["erreur"][:100]))

    if args.a1_csv:
        jointure = joindre_a1(catalogue, args.a1_csv)
        rapport["jointure_a1"] = jointure
        for resultat in jointure["a1"]:
            if "erreur" in resultat:
                print("Jointure %s : ERREUR %s" % (resultat["csv"], resultat["erreur"]))
                continue
            print("Jointure %s : %d/%d resolus (%s), %d non resolus"
                  % (resultat["csv"], resultat["resolus"], resultat["total"],
                     ", ".join("%s %d" % kv for kv in sorted(resultat["par_confiance"].items())),
                     resultat["non_resolus"]))

    if args.json:
        rapport["sortie_csv"] = str(sortie)
        Path(args.json).write_text(json.dumps(rapport, ensure_ascii=False, indent=2),
                                   encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
