#!/usr/bin/env python3
"""Chemins du disque privé dans les carnets : inventaire et retrait (#34209).

Des carnets citent au lecteur un chemin de disque de l'équipe
(``G:\\Mon Drive\\…``) qu'il ne peut pas ouvrir. Cet organe a deux modes.

**Lister** (défaut) : chaque mention devient une ligne de la table de
correspondance ``carnet, cellule, référence, chemin``. La table se dépose à
côté du gisement, jamais dans le dépôt : elle porte les chemins privés.

**Retirer** (``--retire``) : la mention disparaît des seules cellules markdown,
et seulement quand la ligne **privée du chemin** porte encore une adresse
publique (URL, DOI, arXiv ou ISBN). Un identifiant qui n'existe que dans le
nom du fichier disparaîtrait avec lui : il ne compte pas. Le code et les
sorties ne sont jamais touchés. Sans ``--apply``, rien n'est écrit.

Les formes retirables sont une liste fermée (clause « Copie archivée : … »,
lien markdown vers la copie, parenthèse ne portant que le chemin). Toute autre
forme est rendue « à la main » et laissée telle quelle.

Les identifiants viennent du catalogue de
``scripts/bibliography/build_bibliography_identifier_catalog.py``, et de la
première page des fichiers cités que le catalogue ne couvre pas.

Usage:
  python scripts/notebook_tools/private_drive_mentions.py
  python scripts/notebook_tools/private_drive_mentions.py \\
      --catalogue <travaux>/IDENTIFIANTS-catalogue-2026-12-16.csv \\
      --out <travaux>/correspondance-carnets-chemins.csv
  python scripts/notebook_tools/private_drive_mentions.py --retire <dossier>
  python scripts/notebook_tools/private_drive_mentions.py --retire --apply <dossier>

Codes de sortie : 0 passe faite, 2 erreur d'appel ou carnet illisible.
"""

from __future__ import annotations

import argparse
import csv
import json
import re
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT / "scripts" / "bibliography"))

import build_bibliography_identifier_catalog as catalogue_biblio  # noqa: E402

#: Début d'un chemin du disque de l'équipe, quel que soit le séparateur. Les
#: sources de code doublent les antislashs : d'où le ``+``. Sans lettre de
#: lecteur, seul ``Mon Drive/MyIA/`` compte : « Mon Drive » est aussi le
#: dossier personnel d'un lecteur sous Colab.
PRIVATE_PATH_RE = re.compile(
    r"(?:[A-Za-z]:[\\/]+|/mnt/[a-z]/)Mon Drive[\\/]+"
    r"|Mon Drive[\\/]+(?=MyIA[\\/])")

GISEMENT = "Bibliographie IA/"

#: Extensions qui terminent un chemin écrit sans délimiteur.
EXTENSIONS = r"\.(?:pdf|html?|txt|md|csv|json|epub|djvu|mp3|mp4|vtt|srt|zip)"
BARE_END_RE = re.compile(EXTENSIONS + r"(?![\w])", re.IGNORECASE)

NAME_RE = re.compile(r"^(?P<annee>\d{4}) - (?P<auteur>.+?) - (?P<titre>.+)$")

#: Adresse qu'un lecteur peut suivre.
PUBLIC_RE = re.compile(
    r"https?://[^\s)\]>\"'`]+"
    r"|\b10\.\d{4,9}/[^\s\"'<>,;`]+"
    r"|\barXiv\s*:?\s*(?:\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})"
    r"|\bISBN(?:-1[03])?\s*:?\s*[\dXx][\dXx -]{8,16}[\dXx]",
    re.IGNORECASE,
)

#: Libellés qui introduisent une copie privée. Liste fermée, tirée des carnets.
LABEL = (
    r"(?i:Copies? (?:archivées?|déposées?)(?: (?:au|dans le) gisement(?: partagé| cluster)?)?|"
    r"Copie|Source archivée|Archivé|Archive|Gisement(?: cluster| partagé)?|"
    r"Source biblio cluster|PDF en biblio canonique|Bibliothèque canonique privée)"
)
#: Empreinte du fichier archivé, complète ou tronquée.
CHECKSUM = r"(?i:sha8|sha-?256)(?: préfixe)?\s*`[0-9A-Fa-f.…]{8,80}`"
#: Seules les précisions sur le fichier partent avec la mention : une parenthèse
#: qui cite des pages ou une édition informe le lecteur et reste à la main.
INTEGRITY = (
    r"(?:\s*\(" + CHECKSUM + r"\)|\s*\(\d[\d   ]*octets\)|\s*\(hors dépôt\)"
    r"|,\s*empreinte md5 `[0-9A-Fa-f]{32}`)?"
)
#: Une clause commence en tête de ligne (après puce, citation, emphase) ou
#: après une fin de phrase, et s'achève en fin de ligne ou avant une majuscule.
#: Une parenthèse qui suit commenterait un chemin disparu : à la main.
CLAUSE_START = r"(?:(?P<tete>^\s*(?:(?:[-*+>]|\d+\.)\s+)*)|(?<=[.!?»] ))"
CLAUSE_END = r"(?=\s*$|\s+[A-ZÀ-Ý\[*_])"


def _labelled(chemin_brut: str) -> str:
    """Motif « libellé : `chemin` » et précisions sur le fichier."""
    return (r"(?P<emph>\*\*|\*|_)?" + LABEL + r"(?:\*\*)?\s*:\s*(?:\*\*)?\s*"
            + r"`" + re.escape(chemin_brut) + r"`" + INTEGRITY)


def _strip_clause(ligne: str, chemin_brut: str) -> str | None:
    """Ligne sans la clause qui porte le chemin ; ``None`` si aucune forme."""
    emphase = r"(?(emph)(?:(?P=emph))?)"
    # « Phrase. Copie archivée : `chemin`. Suite. »
    phrase = re.search(CLAUSE_START + _labelled(chemin_brut) + r"\.?" + emphase
                       + CLAUSE_END, ligne)
    if phrase:
        tete = phrase.group("tete") or ""
        return ligne[:phrase.start()] + tete + ligne[phrase.end():].lstrip()
    # « Référence — copie archivée : `chemin`. » : le point final reste à la
    # référence quand elle n'en portait pas.
    tiret = re.search(r"\s+(?:—|–|--)\s+" + _labelled(chemin_brut) + emphase
                      + r"(?=\.?(?:\s|$))", ligne)
    if tiret:
        avant, apres = ligne[:tiret.start()], ligne[tiret.end():]
        if avant.endswith((".", "!", "?")) and apres.startswith("."):
            apres = apres[1:]
        return avant + apres
    # « Référence. `chemin` » : une phrase faite du seul chemin.
    seul = re.search(r"(?<=[.!?]) `" + re.escape(chemin_brut) + r"`" + INTEGRITY
                     + r"\.?\s*$", ligne)
    if seul:
        return ligne[:seul.start()]
    return None


@dataclass
class Mention:
    """Une occurrence d'un chemin privé dans une ligne."""

    debut: int
    fin: int
    brut: str
    delimiteur: str

    @property
    def chemin(self) -> str:
        return re.sub(r"[\\/]+", "/", self.brut).strip()

    @property
    def relatif(self) -> str:
        """Chemin relatif au gisement, ``""`` hors gisement."""
        _, trouve, reste = self.chemin.partition(GISEMENT)
        return reste if trouve else ""


def _balanced_end(texte: str, debut: int) -> int:
    """Fin d'une cible de lien markdown : la parenthèse fermante non appariée."""
    profondeur = 0
    for i in range(debut, len(texte)):
        if texte[i] == "(":
            profondeur += 1
        elif texte[i] == ")":
            if profondeur == 0:
                return i
            profondeur -= 1
    return len(texte)


def find_mentions(ligne: str) -> list[Mention]:
    """Toutes les mentions de chemin privé d'une ligne."""
    mentions: list[Mention] = []
    position = 0
    while True:
        trouve = PRIVATE_PATH_RE.search(ligne, position)
        if trouve is None:
            return mentions
        debut = trouve.start()
        avant = ligne[debut - 1] if debut else ""
        if avant in ("`", '"', "'"):
            fin = ligne.find(avant, debut)
            fin = len(ligne) if fin < 0 else fin
        elif avant == "<":
            fin = ligne.find(">", debut)
            fin = len(ligne) if fin < 0 else fin
        elif ligne[max(0, debut - 2):debut] == "](":
            fin = _balanced_end(ligne, debut)
        else:
            extension = BARE_END_RE.search(ligne, debut)
            fin = extension.end() if extension else len(ligne.rstrip(" *_.)\"'\n"))
        fin = max(fin, trouve.end())
        mentions.append(Mention(debut, fin, ligne[debut:fin], avant))
        position = fin


def _unclosed(texte: str, mention: Mention) -> bool:
    """Le chemin atteint la fin de ligne sans son délimiteur fermant."""
    lien = texte[max(0, mention.debut - 2):mention.debut] == "]("
    delimite = lien or mention.delimiteur in ("`", '"', "'", "<")
    return delimite and mention.fin >= len(texte)


def unwrap(lignes: list[str], i: int) -> str:
    """Ligne ``i`` recollée quand un chemin délimité se poursuit à la suivante.

    Le markdown rend ce retour à la ligne comme une espace : sans recollement,
    la table porterait un chemin tronqué.
    """
    texte = lignes[i].rstrip()
    for suite in lignes[i + 1:i + 4]:
        mentions = find_mentions(texte)
        if not mentions or not _unclosed(texte, mentions[-1]):
            break
        # Coupé après un séparateur, le chemin reprend sans espace.
        texte += ("" if texte.endswith(("\\", "/")) else " ") + suite.strip()
    return texte


def public_addresses(ligne: str) -> list[str]:
    """Adresses publiques d'une ligne, chemins privés exclus."""
    reste = ligne
    for mention in reversed(find_mentions(ligne)):
        reste = reste[:mention.debut] + reste[mention.fin:]
    return [m.group(0).rstrip(".,;:*") for m in PUBLIC_RE.finditer(reste)]


def parse_reference(relatif: str) -> dict[str, str]:
    """Année, auteur et titre lus dans la convention de nommage du gisement."""
    vide = {"annee": "", "auteur": "", "titre": ""}
    if not relatif or relatif.endswith("/"):
        return vide
    nom = relatif.rsplit("/", 1)[-1]
    nom = re.sub(EXTENSIONS + r"$", "", nom, flags=re.IGNORECASE)
    lu = NAME_RE.match(nom)
    return lu.groupdict() if lu else {**vide, "titre": nom}


def _residual(ligne: str, mention: Mention) -> tuple[str, str]:
    """Ligne privée d'une mention et forme reconnue (``""`` : à la main)."""
    brut = re.escape(mention.brut)
    if mention.delimiteur == "`":
        reste = _strip_clause(ligne, mention.brut)
        if reste is not None:
            return reste, "clause"
        parenthese = re.compile(
            r"\s*\(`" + brut + r"`(?:,?\s*" + CHECKSUM + r")?\)")
        if parenthese.search(ligne):
            return parenthese.sub("", ligne, count=1), "parenthese"
        return ligne, ""
    lien = re.compile(
        r"(?P<sep>\s*(?:—|–|;)\s*|\s+)?(?P<par>\()?"
        r"\[[^\]]*(?:[Cc]opie|[Aa]rchiv)[^\]]*\]\(<?" + brut + r">?\)(?(par)\))")
    if lien.search(ligne):
        return lien.sub("", ligne, count=1), "lien"
    return ligne, ""


def retire_line(ligne: str) -> tuple[str, str]:
    """Rend ``(ligne sans chemin, forme)``.

    La ligne est rendue inchangée, avec le motif, quand aucune adresse publique
    ne resterait au lecteur ou quand une mention n'a pas une forme retirable.
    """
    if not find_mentions(ligne):
        return ligne, "sans mention"
    if not public_addresses(ligne):
        return ligne, "sans adresse publique"
    formes: list[str] = []
    courante = ligne
    while mentions := find_mentions(courante):
        suivante, forme = _residual(courante, mentions[0])
        if not forme:
            return ligne, "à la main"
        formes.append(forme)
        courante = suivante
    if not public_addresses(courante):
        return ligne, "sans adresse publique"
    return courante.rstrip(), "+".join(formes)


def retire_source(source: str) -> tuple[str, list[tuple[int, str, str]]]:
    """Retire les mentions d'une source markdown ; rend les lignes changées."""
    sortie: list[str] = []
    changes: list[tuple[int, str, str]] = []
    for numero, ligne in enumerate(source.split("\n"), 1):
        nouvelle, _ = retire_line(ligne)
        if nouvelle != ligne:
            changes.append((numero, ligne, nouvelle))
        sortie.append(nouvelle)
    return "\n".join(sortie), changes


# --- Lecture et écriture des carnets ---------------------------------------


def _join(valeur: str | list[str]) -> str:
    return "".join(valeur) if isinstance(valeur, list) else valeur


def _split_source(texte: str) -> list[str]:
    morceaux = re.split(r"(?<=\n)", texte)
    return [m for m in morceaux if m]


STRING_RE = re.compile(r'"(?:\\.|[^"\\])*"')


def _encode(ancien: str, valeur: str | list[str]) -> str:
    """Encode une valeur ``source`` avec la mise en forme de l'ancienne."""
    jetons = list(STRING_RE.finditer(ancien))
    connus = {json.loads(j.group(0)): j.group(0) for j in jetons}
    ascii_seul = ancien.isascii() and "\\u" in ancien

    def jeton(texte: str) -> str:
        return connus.get(texte) or json.dumps(texte, ensure_ascii=ascii_seul)

    if isinstance(valeur, str):
        return jeton(valeur)
    if not valeur:
        return "[]"
    ouverture = ancien[:jetons[0].start()]
    fermeture = ancien[jetons[-1].end():]
    separateur = (ancien[jetons[0].end():jetons[1].start()] if len(jetons) > 1
                  else "," + ouverture[1:])
    return ouverture + separateur.join(map(jeton, valeur)) + fermeture


def rewrite_sources(original: str, sources: dict[int, str | list[str]]) -> str | None:
    """Remplace les seules valeurs ``source`` visées dans le texte du carnet.

    La mise en forme du fichier est conservée, même irrégulière (des carnets
    portent une indentation qu'aucune resérialisation ne reproduit). ``None``
    si le résultat relu n'est pas exactement le carnet attendu.
    """
    carnet = json.loads(original)
    decodeur = json.JSONDecoder()
    valeurs = ((m.end(), *decodeur.raw_decode(original, m.end()))
               for m in re.finditer(r'"source"\s*:\s*', original))
    remplacements = []
    for index, cellule in enumerate(carnet["cells"]):
        for debut, valeur, fin in valeurs:
            if valeur == cellule.get("source"):
                break
        else:
            return None
        if index in sources:
            texte = _encode(original[debut:fin], sources[index])
            remplacements.append((debut, fin, texte))
            cellule["source"] = sources[index]
    resultat = original
    for debut, fin, texte in reversed(remplacements):
        resultat = resultat[:debut] + texte + resultat[fin:]
    return resultat if json.loads(resultat) == carnet else None


def retire_notebook(chemin: Path, apply: bool) -> tuple[list, str]:
    """Retire les mentions d'un carnet ; rend ``(changements, refus)``."""
    original = chemin.read_bytes().decode("utf-8")
    changements = []
    sources: dict[int, str | list[str]] = {}
    for index, cellule in enumerate(json.loads(original).get("cells", [])):
        if cellule.get("cell_type") != "markdown":
            continue
        source = cellule.get("source", "")
        nouvelle, lignes = retire_source(_join(source))
        if not lignes:
            continue
        changements.extend((index, *ligne) for ligne in lignes)
        sources[index] = _split_source(nouvelle) if isinstance(source, list) else nouvelle
    if not changements or not apply:
        return changements, ""
    rendu = rewrite_sources(original, sources)
    if rendu is None:
        return changements, "réécriture non fidèle, carnet non écrit"
    chemin.write_bytes(rendu.encode("utf-8"))
    return changements, ""


def iter_texts(carnet: dict):
    """``(index, id, nature, texte)`` des sources et des sorties."""
    for index, cellule in enumerate(carnet.get("cells", [])):
        identifiant = cellule.get("id", "")
        yield index, identifiant, cellule.get("cell_type", ""), _join(cellule.get("source", ""))
        for sortie in cellule.get("outputs", []) or []:
            textes = [_join(sortie.get("text", ""))]
            textes += [_join(v) for v in (sortie.get("data") or {}).values()
                       if isinstance(v, (str, list))]
            textes += [_join(sortie.get("traceback", []))]
            yield index, identifiant, "sortie", "\n".join(t for t in textes if t)


def collect_rows(chemin: Path, nom: str) -> list[dict]:
    """Une ligne de table par mention d'un carnet."""
    carnet = json.loads(chemin.read_text(encoding="utf-8"))
    lignes: list[dict] = []
    for index, identifiant, nature, texte in iter_texts(carnet):
        physiques = texte.split("\n")
        for numero, ligne in enumerate(physiques, 1):
            mentions = find_mentions(ligne)
            if not mentions:
                continue
            adresses = public_addresses(ligne)
            forme = "hors markdown"
            if nature == "markdown":
                forme = retire_line(ligne)[1]
                recollee = unwrap(physiques, numero - 1)
                mentions = find_mentions(recollee)[:len(mentions)]
            for mention in mentions:
                lignes.append({
                    "carnet": nom,
                    "cellule": index,
                    "id_cellule": identifiant,
                    "nature": nature,
                    "ligne": numero,
                    "chemin": mention.chemin,
                    "chemin_gisement": mention.relatif,
                    **parse_reference(mention.relatif),
                    "adresses_sur_la_ligne": " ; ".join(adresses),
                    "retrait": forme,
                })
    return lignes


# --- Référence lisible ------------------------------------------------------


def load_catalogue(chemin: Path | None) -> dict[str, list[dict]]:
    index: dict[str, list[dict]] = {}
    if chemin:
        for entree in catalogue_biblio.lire_catalogue(chemin):
            index.setdefault(entree["chemin_gisement"], []).append(entree)
    return index


def identifiers_for(relatif: str, catalogue: dict, root: Path | None,
                    pages: int) -> tuple[list[dict], str]:
    """Identifiants d'un fichier cité et sa présence dans le gisement."""
    presence = ""
    fichier = None
    if root and relatif and root.is_dir():
        fichier = root / relatif
        presence = ("dossier" if fichier.is_dir()
                    else "oui" if fichier.is_file() else "non")
    entrees = list(catalogue.get(relatif, []))
    if not entrees and relatif and not relatif.endswith("/"):
        entrees = catalogue_biblio.extraire_du_nom(Path(relatif).stem)
        if not entrees and pages and presence == "oui" and relatif.lower().endswith(".pdf"):
            texte, _ = catalogue_biblio.lire_premieres_pages(fichier, pages)
            if texte:
                entrees = [{**e, "source": "premiere_page"}
                           for e in catalogue_biblio.extraire_du_texte(texte)]
    return [e for e in entrees if e.get("confiance") == "elevee"], presence


def readable_reference(ligne: dict, identifiants: list[dict]) -> tuple[str, str]:
    """``(référence lisible, fiabilité de l'identifiant)``.

    Un identifiant du nom de fichier ou d'une résolution vérifiée l'emporte ;
    à défaut, un identifiant de première page ne vaut que s'il est seul, et
    reste à confirmer (la page peut citer un autre travail).
    """
    surs = [e for e in identifiants if e.get("source") != "premiere_page"]
    lus = surs or identifiants
    distincts = sorted({(e["type_id"], e["id"]) for e in lus})
    if not ligne["auteur"]:
        base = ligne["titre"]
    else:
        base = "%s (%s), « %s »" % (ligne["auteur"], ligne["annee"], ligne["titre"])
    if len(distincts) != 1:
        return base, ("aucun identifiant" if not distincts else "plusieurs identifiants")
    nature, valeur = distincts[0]
    # « (arXiv 2607.08012) » dans un nom de fichier répéterait l'identifiant.
    base = re.sub(r"\s*\((?:arXiv|DOI|doi)[^()]*" + re.escape(valeur) + r"[^()]*\)",
                  "", base)
    suffixe = "arXiv:%s" % valeur if nature == "arxiv" else "DOI %s" % valeur
    return ("%s, %s" % (base, suffixe) if base else suffixe,
            "sûr" if surs else "première page, à confirmer")


COLONNES = ("carnet", "cellule", "id_cellule", "nature", "ligne", "reference",
            "identifiant", "annee", "auteur", "titre", "adresses_sur_la_ligne",
            "retrait", "present_dans_gisement", "chemin_gisement", "chemin")


def enrich(lignes: list[dict], catalogue: dict, root: Path | None, pages: int) -> None:
    """Ajoute à chaque ligne la référence lisible et la présence du fichier."""
    cache: dict[str, tuple[list[dict], str]] = {}
    for ligne in lignes:
        relatif = ligne["chemin_gisement"]
        if relatif not in cache:
            cache[relatif] = identifiers_for(relatif, catalogue, root, pages)
        identifiants, presence = cache[relatif]
        ligne["reference"], ligne["identifiant"] = readable_reference(ligne, identifiants)
        ligne["present_dans_gisement"] = presence


def write_table(lignes: list[dict], sortie: Path) -> None:
    sortie.parent.mkdir(parents=True, exist_ok=True)
    with open(sortie, "w", newline="", encoding="utf-8-sig") as flux:
        ecrivain = csv.DictWriter(flux, fieldnames=COLONNES, extrasaction="ignore")
        ecrivain.writeheader()
        ecrivain.writerows(lignes)


# --- Ligne de commande ------------------------------------------------------


def list_notebooks(cibles: list[str], racine: Path) -> list[Path]:
    """Carnets suivis par git sous les cibles (tout le dépôt par défaut)."""
    fichiers: list[Path] = []
    for cible in cibles or ["."]:
        chemin = racine / cible
        if chemin.is_file():
            fichiers.append(chemin)
            continue
        suivis = subprocess.run(
            ["git", "-C", str(chemin), "ls-files", "-z", "--", "*.ipynb"],
            capture_output=True, check=True).stdout.decode("utf-8")
        fichiers.extend(chemin / nom for nom in suivis.split("\0") if nom)
    return fichiers


def _might_match(chemin: Path) -> bool:
    """Tri rapide avant lecture JSON."""
    return b"Mon Drive" in chemin.read_bytes()


def main(argv: list[str] | None = None) -> int:
    for flux in (sys.stdout, sys.stderr):
        if hasattr(flux, "reconfigure"):
            flux.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cibles", nargs="*", help="carnets ou dossiers (défaut : le dépôt)")
    ap.add_argument("--repo", type=Path, default=REPO_ROOT, help="racine du dépôt")
    ap.add_argument("--out", type=Path, help="table de correspondance (CSV), hors dépôt")
    ap.add_argument("--catalogue", type=Path, help="catalogue d'identifiants (CSV)")
    ap.add_argument("--gisement", type=Path, default=Path(catalogue_biblio.DEFAULT_ROOT))
    ap.add_argument("--pages", type=int, default=2,
                    help="premières pages lues pour un fichier absent du catalogue (0 : aucune)")
    ap.add_argument("--retire", action="store_true", help="retirer les mentions retirables")
    ap.add_argument("--apply", action="store_true", help="écrire (avec --retire)")
    args = ap.parse_args(argv)

    if args.apply and not args.retire:
        ap.error("--apply demande --retire")
    if args.out and args.out.resolve().is_relative_to(args.repo.resolve()):
        ap.error("la table porte des chemins privés : --out doit être hors du dépôt")
    if args.catalogue and not args.catalogue.is_file():
        ap.error("catalogue introuvable : %s" % args.catalogue)

    carnets = [p for p in list_notebooks(args.cibles, args.repo) if _might_match(p)]
    lignes: list[dict] = []
    for carnet in carnets:
        nom = carnet.resolve().relative_to(args.repo.resolve()).as_posix()
        try:
            lignes.extend(collect_rows(carnet, nom))
        except (ValueError, OSError) as erreur:
            print("ILLISIBLE %s : %s" % (nom, erreur), file=sys.stderr)
            return 2

    natures = Counter(ligne["nature"] for ligne in lignes)
    print("Carnets avec un chemin privé : %d" % len({l["carnet"] for l in lignes}))
    print("Mentions : %d (%s)" % (len(lignes), ", ".join(
        "%s %d" % paire for paire in sorted(natures.items()))))
    print("Sort du mode retrait : %s" % ", ".join(
        "%s %d" % paire for paire in Counter(l["retrait"] for l in lignes).most_common()))

    if args.out:
        enrich(lignes, load_catalogue(args.catalogue), args.gisement, args.pages)
        write_table(lignes, args.out)
        print("Identifiant des références : %s" % ", ".join(
            "%s %d" % paire for paire in Counter(l["identifiant"] for l in lignes).most_common()))
        print("Fichier présent dans le gisement : %s" % ", ".join(
            "%s %d" % (cle or "non mesuré", n) for cle, n in
            Counter(l["present_dans_gisement"] for l in lignes).most_common()))
        print("Table écrite : %s" % args.out)

    if args.retire:
        changes = touches = 0
        for carnet in carnets:
            lot, refus = retire_notebook(carnet, args.apply)
            if not lot:
                continue
            nom = carnet.resolve().relative_to(args.repo.resolve()).as_posix()
            touches += 1
            changes += len(lot)
            if refus:
                print("REFUS %s : %s" % (nom, refus), file=sys.stderr)
            for cellule, numero, avant, apres in lot:
                print("%s cellule %d ligne %d" % (nom, cellule, numero))
                print("  - %s" % avant)
                print("  + %s" % apres)
        print("%s : %d ligne(s) dans %d carnet(s)"
              % ("Écrit" if args.apply else "À écrire avec --apply", changes, touches))
    return 0


if __name__ == "__main__":
    sys.exit(main())
