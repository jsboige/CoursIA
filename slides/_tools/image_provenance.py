"""Census de provenance des images referencees par les decks Slidev (etape 0 de #28828).

L'arbre ne porte aucun manifeste disant d'ou vient chaque image d'un deck. Cet organe mesure
ce que l'arbre **etablit**, et rien de plus, image par image :

  - ``porteur`` : par quelle voie le fichier est entre dans l'arbre ;
  - ``diapositive`` : les diapositives Slidev qui le montrent, et la diapositive du PPTX
    d'origine quand elle se reconstitue ;
  - ``origine`` : la source declaree, quand le texte du deck ou le fichier de declarations
    en nomme une ;
  - ``licence_etablie``, ``remplacable`` : des jugements, jamais mesures ici -- ils viennent
    du fichier de declarations, ou restent vides.

Il ne mesure ni l'auteur d'une figure, ni sa licence : ce sont les deux colonnes que les
tranches de l'EPIC remplissent, une image a la fois, en ecrivant une declaration.

Usage ::

    python slides/_tools/image_provenance.py            # ecrit la page et la table
    python slides/_tools/image_provenance.py --check    # exit 1 si elles ont derive
    python slides/_tools/image_provenance.py --json     # verdict machine

Sorties, generees, jamais editees a la main :

  - ``docs/reference/slides-image-provenance.md`` : resume par deck et listes ;
  - ``docs/reference/slides-image-provenance.tsv`` : une ligne par image referencee.

Declarations, ecrites a la main et relues par l'organe :
``slides/_tools/image_provenance_declarations.tsv``. Une ligne qui nomme une image
non referencee, qui declare deux fois la meme image ou qui porte une valeur hors bareme
fait sortir l'organe en 2 : une declaration fausse ne se devine pas, elle se refuse.

Ce que l'organe etablit, et sur quelle preuve
----------------------------------------------

**``img_NNN`` est un media embarque du PPTX, pas une decoupe de page.** Le convertisseur
``slides/_tools/pptx_to_marp.py`` (retire en #21361) copiait dans ``<deck>/images/`` les
medias extraits par ``slide_tools.extract_images``, numerotes ``img_001``, ``img_002``...
dans l'ordre des diapositives du PPTX. Tout fichier a rang numerique est entre par un seul
commit, la baseline ``29531827cf9`` (679 ajouts, par aucun autre) ; cinq ``img_*`` au nom
descriptif sont entres plus tard par quatre commits, et la regle de classement les met a part.
La decoupe de page est ecartee par la mesure : aucun ``img_*`` du deck 06
ne s'apparie aux rendus ``pptx-reference/`` (correlation normalisee maximale 0,89 sur 12
images essayees a sept echelles, pour un seuil de 0,98).

**Des rangs sont sortis de l'arbre depuis.** Mesure du 2026-11-27 (``git ls-tree -r`` de la
baseline contre l'arbre du head) : 56 des 679 chemins ``<deck>/images/img_NNN.*`` de la baseline
n'y sont plus -- 38 deplaces vers ``public/images/`` a nom et contenu identiques (deck 01),
2 doublons retires dont le contenu reste sous un autre nom (deck 01 : ``img_025`` etait une copie
de ``img_022``, ``img_026`` de ``img_023``), 2 renommes ``slide_20_img_*`` (deck 07) et 14
retires sans descendant (02 : 1, 08 : 3, S3 : 10). C'est pourquoi plusieurs decks sont
``partiels`` et non ``certifies`` : ``rang_manquant`` mesure un retrait dans l'arbre, pas un
defaut de cumul de l'organe. La page ne peut pas recalculer ce compte (elle se regenere sans
lire l'historique git) : elle porte les rangs manquants deck par deck, cette docstring porte la
mesure datee.

**La diapositive PPTX d'origine se reconstitue par cumul.** ``extracted/inventory.json``
compte les images de chaque diapositive du PPTX ; le rang d'un ``img_NNN`` tombe dans une
tranche cumulee, donc sur une diapositive. La reconstitution n'est publiee que jusqu'au
premier rang manquant sur le disque : un fichier retire decale tous les suivants, et
l'organe prefere ne rien dire plutot que deplacer une image sur une mauvaise diapositive.
Le deck est dit ``certifie`` quand il porte exactement les ``total_images`` rangs annonces.

**Un rang peut etre retire de facon declaree (#36164).** ``image_provenance_retirements.tsv``
porte une ligne par rang ``img_NNN`` remplace par du texte, dont le retrait du disque est
voulu (date, issue, motif) : l'organe le compte parmi les ``retirees_declarees``, il ne
decale pas le cumul des rangs suivants et ne fait pas de ``rang_manquant``. Un retrait non
declare reste un rang manquant : la page distingue les deux comptes.

**Un ``img_*`` n'est pas forcement un media du PPTX.** Une image remplacee depuis la
baseline garde son nom : ``S3-acculturation/images/img_101.png`` est generee par le
``gen_img_101.py`` voisin (#12278). La regle lit donc le generateur voisin avant le nom.

Le temoin a reponse connue est calcule par ``temoin_par_deck``, rejoue par
``tests/test_image_provenance.py`` (``test_temoin_sur_arbre_reel``) et publie par la page : sur
les decks certifies, un mot de contenu de l'``alt`` se retrouve dans le texte de la diapositive
PPTX reconstituee bien plus souvent que dans celui d'une diapositive tiree au hasard (graine 7).
Sans cet ecart, deux erreurs de cumul pourraient se compenser sans qu'on le voie.

Le temoin n'est pas egalement reparti, et l'agregat le cache : la page publie un compte par deck
et ne dit un deck ``soutenu`` que si la probabilite d'obtenir autant de touches par hasard reste
au plus de 1 % (esperance exacte du tirage uniforme, queue d'une somme de Bernoulli
independantes). Sur un deck ou le temoin est non concluant, la certification repose sur le
compte des rangs, pas sur le temoin, et la page le dit.
"""

from __future__ import annotations

import argparse
import json
import random
import re
import sys
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any
from urllib.parse import unquote

REPO_ROOT = Path(__file__).resolve().parents[2]
DECLARATIONS = "slides/_tools/image_provenance_declarations.tsv"
# Retraits declares (#36164) : un rang remplace par du texte, dont le retrait du
# disque est voulu. Lu a cote des declarations (meme dossier) ; absent = aucun.
RETIREMENTS_NOM = "image_provenance_retirements.tsv"
RETIREMENT_COLUMNS = ["deck", "image", "date", "issue", "motif"]
PAGE_MD = "docs/reference/slides-image-provenance.md"
PAGE_TSV = "docs/reference/slides-image-provenance.tsv"
BASELINE_COMMIT = "29531827cf9"

IMG_EXT = {".png", ".jpg", ".jpeg", ".gif", ".svg", ".webp", ".bmp"}

# Mesure datee, faite une fois hors de l'organe : elle lit l'historique git, la page ne le lit pas.
MESURE_SORTIS = (
    "Mesure du 27 novembre 2026 (`git ls-tree -r` de la baseline contre l'arbre) : 56 des 679 "
    "chemins ont quitté `images/` — 38 déplacés vers `public/images/` à nom et contenu identiques "
    "(deck 01), 2 doublons retirés dont le contenu reste sous un autre nom (deck 01), 2 renommés "
    "`slide_20_img_*` (deck 07), 14 retirés sans descendant (02 : 1, 08 : 3, S3 : 10)."
)

PORTEUR_MEDIA = "PPTX-media"
PORTEUR_RENDU = "PPTX-rendu"
PORTEUR_CAPTURE = "capture"
PORTEUR_GENERE = "genere"
PORTEUR_NOMME = "nomme"
PORTEUR_INCONNU = "non-classe"

STATUT_HORS = "hors-EPIC"
STATUT_DECLAREE = "origine-declaree-licence-non-etablie"
STATUT_NON_ETABLIE = "origine-non-etablie"

LICENCE_OUI = "oui"
LICENCE_NON = "non"
REMPLACABLE = {"oui", "non", "nc"}
DECL_COLUMNS = ["deck", "image", "origine", "licence", "remplacable", "preuve"]

# Un alt qui nomme une source tiersse declare d'ou vient la figure.
MARQUEURS_SOURCE = re.compile(r"\b(AIMA|Russell|Norvig|Wikipedia|Wikimedia|Wikiversity)\b")

TAG_IMG = re.compile(r"<img\b[^>]*>|!\[[^\]]*\]\([^)]*\)")
# Composant Slidev du deck 06 : <LearningFigure file="img_001.png" alt="..." /> ; le
# composant resout le fichier sous <deck>/images/ (glob '../images/*'), d'ou la
# normalisation en "images/<fichier>" dans references_diapositive (#36162).
TAG_LEARNING_FIGURE = re.compile(r"<LearningFigure\b[^>]*>")
FILE_PROP = re.compile(r'file="([^"]+)"')
SRC = re.compile(r'(?:src|srcset)="([^"]+)"|\]\(([^)\s]+)[^)]*\)')
ALT = re.compile(r'alt="([^"]*)"')
URL_CSS = re.compile(r"url\(['\"]?([^)'\"]+)['\"]?\)")
DISTANT = re.compile(r"^(https?:|data:|//)")
NOM_MEDIA = re.compile(r"img_(\d+)$")
NOM_BRUT = re.compile(r"slide_(\d+)_img_\d+$")
NOM_RENDU = re.compile(r"slide-(\d+)$")
CLE_YAML = re.compile(r"^[A-Za-z_][A-Za-z0-9_-]*:")
CLE_SRC = re.compile(r"^\s*src:\s*(\S+)\s*$", re.M)

# Temoin a reponse connue : un mot de contenu d'un alt contre le texte d'une diapositive.
TEMOIN_GRAINE = 7
TEMOIN_MOT_MIN = 6
TEMOIN_SEUIL = 0.01
TEMOIN_STOP = frozenset(
    "schema figure diagramme tableau arbre graphe courbe exemple modele reseau algorithmes "
    "illustration represente montrant capture ecran image canonique".split()
)


class ErreurDeclarations(Exception):
    """Le fichier de declarations contredit l'arbre ou se contredit lui-meme."""


@dataclass(frozen=True)
class Reference:
    """Une occurrence d'image dans une diapositive."""

    src: str
    alt: str


@dataclass(frozen=True)
class Declaration:
    origine: str
    licence: str
    remplacable: str
    preuve: str


@dataclass(frozen=True)
class Retrait:
    """Un rang `img_NNN` retire du disque de facon declaree (#36164)."""

    date: str
    issue: str
    motif: str


@dataclass
class Ligne:
    """Une image referencee, avec tout ce que l'arbre etablit sur elle."""

    deck: str
    image: str  # chemin relatif au deck, separateur /
    porteur: str
    diapositives: list[int] = field(default_factory=list)
    pptx: int | None = None
    alt: str = ""
    origine: str = ""
    licence: str = LICENCE_NON
    remplacable: str = "nc"
    statut: str = STATUT_NON_ETABLIE
    preuve: str = ""


@dataclass(frozen=True)
class IndexPptx:
    """Reconstitution du rang d'un media vers la diapositive du PPTX d'origine."""

    total: int
    presents: int
    diapositive_du_rang: dict[int, int]
    rang_manquant: int | None
    retirees: int = 0  # rangs declares retires (#36164), comptes dans 1..total

    @property
    def certifie(self) -> bool:
        return self.rang_manquant is None and self.presents + self.retirees == self.total


@dataclass(frozen=True)
class TemoinDeck:
    """Le temoin a reponse connue sur un deck certifie : ce qu'il mord, et a quel point."""

    deck: str
    essais: int
    touches: int
    hasard_tire: int  # tirages de la graine : ce que le test controle, au bit pres
    hasard_attendu: float  # esperance exacte du tirage uniforme
    valeur_p: float  # P(X >= touches) sous le tirage uniforme

    @property
    def mord(self) -> bool:
        return self.valeur_p <= TEMOIN_SEUIL


def split_slides(texte: str) -> list[str]:
    """Decoupe un source Slidev en corps de diapositives, numerotes comme au rendu.

    Meme regle que ``slide_tools.count_slidev_slides`` : un ``---`` dans un bloc de code ou
    dans une frontmatter ne separe rien, et une frontmatter par diapositive est attachee a
    la diapositive qui la suit.
    """
    morceaux: list[list[str]] = []
    en_cours: list[str] = []
    cloture: str | None = None
    frontmatter = False
    for i, ligne in enumerate(texte.split("\n")):
        nue = ligne.strip()
        marque = nue[:3]
        if marque in ("```", "~~~"):
            if cloture is None:
                cloture = marque
            elif cloture == marque:
                cloture = None
            en_cours.append(ligne)
            continue
        if cloture is not None:
            en_cours.append(ligne)
            continue
        if i == 0 and nue == "---":
            frontmatter = True
            continue
        if frontmatter and nue == "---":
            frontmatter = False
            continue
        if not frontmatter and nue == "---":
            morceaux.append(en_cours)
            en_cours = []
            continue
        en_cours.append(ligne)
    morceaux.append(en_cours)

    corps: list[str] = []
    for morceau in morceaux:
        lignes = [x.strip() for x in morceau if x.strip()]
        est_frontmatter = bool(lignes) and len(lignes) <= 12 and all(CLE_YAML.match(x) for x in lignes)
        if not est_frontmatter:
            corps.append("\n".join(morceau))
    return corps


def references_diapositive(corps: str) -> list[Reference]:
    """Les images montrees par une diapositive : balise img, markdown, LearningFigure, puis url() CSS."""
    vues: list[Reference] = []
    for marquage in TAG_IMG.finditer(corps):
        texte = marquage.group(0)
        cible = SRC.search(texte)
        if not cible:
            continue
        src = (cible.group(1) or cible.group(2) or "").strip()
        alt = ALT.search(texte)
        vues.append(Reference(src, (alt.group(1) if alt else "").strip()))
    for marquage in TAG_LEARNING_FIGURE.finditer(corps):
        texte = marquage.group(0)
        cible = FILE_PROP.search(texte)
        if not cible:
            continue
        fichier = cible.group(1).strip()
        if "/" not in fichier and "\\" not in fichier:
            fichier = f"images/{fichier}"
        alt = ALT.search(texte)
        vues.append(Reference(fichier, (alt.group(1) if alt else "").strip()))
    dans_balise = {v.src for v in vues}
    for cible in URL_CSS.finditer(TAG_IMG.sub("", corps)):
        src = cible.group(1).strip()
        if src and src not in dans_balise:
            vues.append(Reference(src, ""))
    return vues


def resoudre(src: str, deck: Path, racine: Path) -> Path | None | str:
    """Chemin du fichier vise, ``None`` s'il est absent de l'arbre, ``"distant"`` si reseau.

    Un deck peut ranger ses images sous ``public/`` et les referencer depuis la racine du
    site (``/images/x.png``) : la racine du site est ``<deck>/public`` d'abord, puis la
    racine ``slides/`` comme pour un chemin relatif.
    """
    brut = unquote(src.split("?")[0].split("#")[0].strip())
    if not brut:
        return None
    if DISTANT.match(brut):
        return "distant"
    candidats: list[Path]
    if brut.startswith("/"):
        rel = brut.lstrip("/")
        candidats = [deck / "public" / rel, racine / rel]
    else:
        candidats = [deck / brut, racine / brut]
    for chemin in candidats:
        try:
            if chemin.is_file():
                return chemin.resolve()
        except OSError:
            continue
    return None


def index_pptx(deck: Path, dossier_images: Path, retires: frozenset[int] = frozenset()) -> IndexPptx | None:
    """Rang d'un ``img_NNN`` vers la diapositive du PPTX, jusqu'au premier rang manquant.

    Un rang declare retire (#36164) compte comme vu pour le cumul : le retrait
    est indexe, il ne decale pas les rangs suivants ni ne fait de ``rang_manquant``.
    """
    inventaire = deck / "extracted" / "inventory.json"
    if not inventaire.is_file():
        return None
    try:
        donnees: dict[str, Any] = json.loads(inventaire.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None
    rang_par_diapositive: dict[int, int] = {}
    rang = 0
    for diapo in donnees.get("slides", []):
        compte = int(diapo.get("image_count") or 0)
        for r in range(rang + 1, rang + compte + 1):
            rang_par_diapositive[r] = int(diapo["number"])
        rang += compte

    presents: set[int] = set()
    try:
        for fichier in dossier_images.iterdir():
            nom = NOM_MEDIA.match(fichier.stem)
            if nom and fichier.is_file():
                presents.add(int(nom.group(1)))
    except OSError:
        return None

    diapositive_du_rang: dict[int, int] = {}
    r = 1
    while r <= rang and (r in presents or r in retires):
        diapositive_du_rang[r] = rang_par_diapositive[r]
        r += 1
    retirees = len({x for x in retires if 1 <= x <= rang})
    return IndexPptx(rang, len(presents), diapositive_du_rang, r if r <= rang else None, retirees)


def _mots_temoin(texte: str) -> list[str]:
    """Les mots de contenu d'un texte : sans accents, en minuscules, hors mots generiques."""
    s = unicodedata.normalize("NFKD", texte or "")
    s = "".join(c for c in s if not unicodedata.combining(c)).lower()
    return [
        m for m in re.sub(r"[^a-z0-9]+", " ", s).split()
        if len(m) >= TEMOIN_MOT_MIN and m not in TEMOIN_STOP
    ]


def _queue_haute(probas: list[float], seuil: int) -> float:
    """P(X >= seuil) pour une somme de Bernoulli independantes de probabilites ``probas``."""
    if seuil <= 0:
        return 1.0
    loi = [1.0]
    for p in probas:
        suivante = [0.0] * (len(loi) + 1)
        for k, masse in enumerate(loi):
            suivante[k] += masse * (1 - p)
            suivante[k + 1] += masse * p
        loi = suivante
    return sum(loi[seuil:]) if seuil < len(loi) else 0.0


def temoin_par_deck(
    lignes: list[Ligne], indices: dict[str, IndexPptx | None], racine: Path, graine: int = TEMOIN_GRAINE
) -> list[TemoinDeck]:
    """Reponse connue, deck par deck : l'alt d'un media se retrouve-t-il sur sa diapositive ?

    Un essai par image certifiee dont l'``alt`` porte un mot de contenu. La diapositive tiree au
    hasard consomme la graine a chaque essai, dans l'ordre des lignes : c'est le tirage que le
    test rejoue au bit pres. La probabilite sous le hasard, elle, est exacte -- elle ne depend
    d'aucun tirage : un deck a peu d'essais ne doit son verdict ni a la chance du tirage.
    """
    hasard = random.Random(graine)
    temoins: list[TemoinDeck] = []
    for deck in sorted(d for d, index in indices.items() if index is not None and index.certifie):
        inventaire = racine / deck / "extracted" / "inventory.json"
        try:
            diapos: list[dict[str, Any]] = json.loads(inventaire.read_text(encoding="utf-8")).get("slides", [])
        except (OSError, ValueError):
            continue
        par_numero = {int(d["number"]): set(_mots_temoin(d.get("text_content", ""))) for d in diapos}
        corpus = list(par_numero.values()) or [set()]
        essais = touches = tire = 0
        probas: list[float] = []
        for ligne in lignes:
            if (
                ligne.deck != deck
                or ligne.pptx is None
                or ligne.pptx not in par_numero
                or not ligne.alt
                or ligne.alt == Path(ligne.image).name
            ):
                continue
            mots = _mots_temoin(ligne.alt)
            if not mots:
                continue
            essais += 1
            touches += any(m in par_numero[ligne.pptx] for m in mots)
            tire += any(m in corpus[hasard.randrange(len(corpus))] for m in mots)
            probas.append(sum(1 for texte in corpus if any(m in texte for m in mots)) / len(corpus))
        if essais:
            temoins.append(TemoinDeck(deck, essais, touches, tire, sum(probas), _queue_haute(probas, touches)))
    return temoins


def classer(fichier: Path, racine: Path) -> tuple[str, int | None, str]:
    """Porteur d'un fichier d'apres sa voie d'entree, sa diapositive au nom, sa preuve."""
    rel = fichier.relative_to(racine)
    deck = rel.parts[0]
    dans_deck = fichier.relative_to(racine / deck)
    dossiers = dans_deck.parts[:-1]

    generateur = fichier.parent / f"gen_{fichier.stem}.py"
    if generateur.is_file():
        return PORTEUR_GENERE, None, f"generateur voisin {generateur.name}"

    if NOM_MEDIA.match(fichier.stem) and "images" in dossiers:
        return PORTEUR_MEDIA, None, f"renomme par pptx_to_marp.py (baseline {BASELINE_COMMIT})"

    brut = NOM_BRUT.match(fichier.stem)
    if brut:
        return PORTEUR_MEDIA, int(brut.group(1)), "media PPTX au nom de l'extracteur (slide_tools.extract_images)"

    if "pptx-reference" in dossiers and NOM_RENDU.match(fichier.stem):
        return PORTEUR_RENDU, None, "rendu de page du PPTX (slide_tools.render_slides)"

    if "screenshots" in dossiers:
        return PORTEUR_CAPTURE, None, "dossier screenshots/"

    if "slidev-export" in dossiers:
        return PORTEUR_GENERE, None, "export du deck Slidev"

    if "images" in dossiers:
        return PORTEUR_NOMME, None, "nom pose a la main (voie d'entree non etablie)"

    return PORTEUR_INCONNU, None, "voie d'entree non etablie"


def lire_declarations(chemin: Path, connues: set[tuple[str, str]]) -> dict[tuple[str, str], Declaration]:
    """Relit le fichier de declarations : une ligne doit nommer une image referencee, une fois."""
    if not chemin.is_file():
        return {}
    lignes = chemin.read_text(encoding="utf-8").splitlines()
    if not lignes:
        return {}
    entete = lignes[0].split("\t")
    if entete != DECL_COLUMNS:
        raise ErreurDeclarations(f"entete attendu {DECL_COLUMNS}, lu {entete}")
    sorties: dict[tuple[str, str], Declaration] = {}
    for numero, ligne in enumerate(lignes[1:], 2):
        if not ligne.strip() or ligne.lstrip().startswith("#"):
            continue
        champs = [c.strip() for c in ligne.split("\t")]
        if len(champs) != len(DECL_COLUMNS):
            raise ErreurDeclarations(f"ligne {numero} : {len(champs)} champs, {len(DECL_COLUMNS)} attendus")
        deck, image, origine, licence, remplacable, preuve = champs
        cle = (deck, image)
        if cle not in connues:
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} n'est pas une image referencee par un deck")
        if cle in sorties:
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} declaree deux fois")
        if licence not in (LICENCE_OUI, LICENCE_NON):
            raise ErreurDeclarations(f"ligne {numero} : licence {licence!r}, attendu oui ou non")
        if remplacable not in REMPLACABLE:
            raise ErreurDeclarations(
                f"ligne {numero} : remplacable {remplacable!r}, attendu {'/'.join(sorted(REMPLACABLE))}"
            )
        if not origine:
            raise ErreurDeclarations(f"ligne {numero} : origine vide")
        sorties[cle] = Declaration(origine, licence, remplacable, preuve)
    return sorties


def lire_retirements(
    chemin: Path, racine: Path, connues: set[tuple[str, str]]
) -> dict[tuple[str, str], Retrait]:
    """Relit les retraits declares (#36164) : un rang `img_NNN` absent du disque,
    non montre, et documente (date, issue, motif). Fichier absent = aucun retrait."""
    if not chemin.is_file():
        return {}
    lignes = chemin.read_text(encoding="utf-8").splitlines()
    if not lignes:
        return {}
    entete = lignes[0].split("\t")
    if entete != RETIREMENT_COLUMNS:
        raise ErreurDeclarations(f"entete attendue {RETIREMENT_COLUMNS}, lue {entete}")
    sorties: dict[tuple[str, str], Retrait] = {}
    for numero, ligne in enumerate(lignes[1:], 2):
        if not ligne.strip() or ligne.lstrip().startswith("#"):
            continue
        champs = [c.strip() for c in ligne.split("\t")]
        if len(champs) != len(RETIREMENT_COLUMNS):
            raise ErreurDeclarations(f"ligne {numero} : {len(champs)} champs, {len(RETIREMENT_COLUMNS)} attendus")
        deck, image, date, issue, motif = champs
        cle = (deck, image)
        if not NOM_MEDIA.match(Path(image).stem):
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} n'est pas un rang img_NNN")
        if cle in connues:
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} est encore montre par un deck")
        if (racine / deck / image).is_file():
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} est encore sur le disque")
        if cle in sorties:
            raise ErreurDeclarations(f"ligne {numero} : {deck}/{image} declare retire deux fois")
        if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", date):
            raise ErreurDeclarations(f"ligne {numero} : date {date!r}, attendu AAAA-MM-JJ")
        if not re.fullmatch(r"#\d+", issue):
            raise ErreurDeclarations(f"ligne {numero} : issue {issue!r}, attendu #NNNN")
        if not motif:
            raise ErreurDeclarations(f"ligne {numero} : motif vide")
        sorties[cle] = Retrait(date, issue, motif)
    return sorties


def _collecter(racine: Path) -> tuple[
    dict[tuple[str, str], Ligne], list[tuple[str, int, str]], list[tuple[str, int, str]]
]:
    """Les lignes brutes (porteur seulement), les references non resolues, les images distantes."""
    lignes: dict[tuple[str, str], Ligne] = {}
    non_resolues: list[tuple[str, int, str]] = []
    distantes: list[tuple[str, int, str]] = []

    for source in sorted(p for p in racine.rglob("slides.md") if "node_modules" not in p.parts):
        deck = source.parent
        nom_deck = deck.relative_to(racine).as_posix()
        for numero, corps in enumerate(split_slides(source.read_text(encoding="utf-8")), 1):
            for reference in references_diapositive(corps):
                cible = resoudre(reference.src, deck, racine)
                if cible == "distant":
                    distantes.append((nom_deck, numero, reference.src))
                    continue
                if cible is None:
                    non_resolues.append((nom_deck, numero, reference.src))
                    continue
                image = cible.relative_to(deck).as_posix()
                cle = (nom_deck, image)
                ligne = lignes.get(cle)
                if ligne is None:
                    porteur, pptx, preuve = classer(cible, racine)
                    ligne = Ligne(nom_deck, image, porteur, pptx=pptx, preuve=preuve)
                    lignes[cle] = ligne
                ligne.diapositives.append(numero)
                if reference.alt and not ligne.alt:
                    ligne.alt = reference.alt
    return lignes, non_resolues, distantes


def recenser(racine: Path, declarations_chemin: Path) -> dict[str, Any]:
    """Le census : une ligne par image referencee, les comptes par deck, les references cassees."""
    racine = racine.resolve()
    lignes, non_resolues, distantes = _collecter(racine)
    declarations = lire_declarations(declarations_chemin, set(lignes))
    # Retraits declares (#36164), lus a cote des declarations ; un rang retire
    # compte pour le cumul de l'index PPTX, il ne fait pas de rang manquant.
    retirements = lire_retirements(
        declarations_chemin.parent / RETIREMENTS_NOM, racine, set(lignes)
    )
    retirements_par_deck: dict[str, set[int]] = defaultdict(set)
    for deck, image in retirements:
        nom = NOM_MEDIA.match(Path(image).stem)
        if nom:
            retirements_par_deck[deck].add(int(nom.group(1)))

    # Diapositive PPTX : un index par deck, lu sur le dossier d'images de la premiere ligne.
    indices: dict[str, IndexPptx | None] = {}
    dossiers_indexes: dict[str, str] = {}
    for ligne in lignes.values():
        if ligne.porteur != PORTEUR_MEDIA or ligne.pptx is not None:
            continue
        nom = NOM_MEDIA.match(Path(ligne.image).stem)
        if not nom:
            continue
        if ligne.deck not in indices:
            parent = Path(ligne.image).parent
            dossiers_indexes[ligne.deck] = "" if parent == Path(".") else parent.as_posix()
            indices[ligne.deck] = index_pptx(
                racine / ligne.deck,
                racine / ligne.deck / parent,
                frozenset(retirements_par_deck.get(ligne.deck, ())),
            )
        index = indices[ligne.deck]
        rang = int(nom.group(1))
        if index is None:
            ligne.preuve += " ; pas d'inventaire PPTX lisible"
        elif rang in index.diapositive_du_rang:
            ligne.pptx = index.diapositive_du_rang[rang]
            ligne.preuve += " ; inventaire cumule, certifie" if index.certifie else " ; inventaire cumule"
        else:
            ligne.preuve += (
                f" ; reconstitution arretee au rang {index.rang_manquant} "
                f"({index.presents} presents pour {index.total} a l'inventaire)"
            )

    # Origine, licence, statut : la declaration d'abord, le texte du deck ensuite.
    for cle, ligne in lignes.items():
        declaration = declarations.get(cle)
        marqueur = MARQUEURS_SOURCE.search(ligne.alt)
        if declaration is not None:
            ligne.origine = declaration.origine
            ligne.licence = declaration.licence
            ligne.remplacable = declaration.remplacable
            if declaration.preuve:
                ligne.preuve = f"{ligne.preuve} ; declaration : {declaration.preuve}"
            ligne.statut = STATUT_HORS if declaration.licence == LICENCE_OUI else STATUT_DECLAREE
        elif marqueur:
            ligne.origine = f"alt : « {ligne.alt} »"
            ligne.statut = STATUT_DECLAREE
        elif ligne.porteur == PORTEUR_RENDU:
            page = NOM_RENDU.match(Path(ligne.image).stem)
            ligne.origine = f"rendu de la page {page.group(1) if page else '?'} du PPTX du deck"

    # Ce qui est sur le disque sans qu'aucun deck ne le montre : la frontiere du census.
    referencees = {(l.deck, l.image) for l in lignes.values()}
    sur_disque: dict[str, Counter[str]] = defaultdict(Counter)
    vues: set[tuple[str, str]] = set()
    for fichier in sorted(racine.rglob("*")):
        if not fichier.is_file() or "node_modules" in fichier.parts:
            continue
        if fichier.suffix.lower() not in IMG_EXT:
            continue
        rel = fichier.relative_to(racine)
        deck = rel.parts[0]
        image = fichier.relative_to(racine / deck).as_posix()
        if (deck, image) in referencees or (deck, image) in vues:
            continue
        vues.add((deck, image))
        dossier = Path(image).parts[0] if len(Path(image).parts) > 1 else "."
        sur_disque[deck][dossier] += 1

    ordonnees = sorted(lignes.values(), key=lambda l: (l.deck, l.image))
    par_deck: dict[str, dict[str, Any]] = {}
    for deck in sorted({l.deck for l in ordonnees} | set(sur_disque)):
        mes = [l for l in ordonnees if l.deck == deck]
        index = indices.get(deck)
        dossier = dossiers_indexes.get(deck)
        montres = {
            int(nom.group(1))
            for l in mes
            if l.porteur == PORTEUR_MEDIA
            and Path(l.image).parent.as_posix() in (dossier, ".")
            and (nom := NOM_MEDIA.match(Path(l.image).stem))
        }
        par_deck[deck] = {
            "referencees": len(mes),
            "porteurs": dict(sorted(Counter(l.porteur for l in mes).items())),
            "statuts": dict(sorted(Counter(l.statut for l in mes).items())),
            "non_referencees": sum(sur_disque.get(deck, Counter()).values()),
            "non_referencees_par_dossier": dict(sorted(sur_disque.get(deck, Counter()).items())),
            "pptx_total": index.total if index is not None else None,
            "pptx_presents": index.presents if index is not None else None,
            "pptx_non_montres": max(index.presents - len(montres), 0) if index is not None else None,
            "pptx_certifie": index.certifie if index is not None else None,
            "retirees_declarees": index.retirees if index is not None else 0,
        }

    # Sources secondaires : les ``deck-*.md`` d'un deck multi-fichiers, inclus ou non par un ``src:``.
    vivantes = sorted(p for p in racine.rglob("slides.md") if "node_modules" not in p.parts)
    inclus_par: dict[Path, list[str]] = {
        source: [Path(s).name for s in CLE_SRC.findall(source.read_text(encoding="utf-8"))]
        for source in vivantes
    }
    secondaires: list[dict[str, Any]] = []
    for source in sorted(p for p in racine.rglob("deck-*.md") if "node_modules" not in p.parts):
        deck = source.parent
        nom_deck = deck.relative_to(racine).as_posix()
        vues: set[str] = set()
        for corps in split_slides(source.read_text(encoding="utf-8")):
            for reference in references_diapositive(corps):
                cible = resoudre(reference.src, deck, racine)
                if isinstance(cible, Path):
                    vues.add(cible.relative_to(deck).as_posix())
        sans_ligne = sum(1 for image in vues if (nom_deck, image) not in referencees)
        secondaires.append(
            {
                "fichier": source.relative_to(racine).as_posix(),
                "images": len(vues),
                "vues": sorted(vues),
                "sans_ligne": sans_ligne,
                "incluse": any(
                    source.name in noms and vivante.parent == deck for vivante, noms in inclus_par.items()
                ),
            }
        )

    return {
        "lignes": ordonnees,
        "par_deck": par_deck,
        "non_resolues": non_resolues,
        "distantes": distantes,
        "declarations": len(declarations),
        "temoin": temoin_par_deck(ordonnees, indices, racine),
        "sources_secondaires": secondaires,
    }


def table_tsv(census: dict[str, Any]) -> str:
    """Une ligne par image referencee : les sept colonnes de l'EPIC, plus le statut et la preuve."""
    colonnes = [
        "deck", "image", "porteur", "diapositive_slidev", "diapositive_pptx",
        "origine", "licence_etablie", "remplacable", "statut", "preuve",
    ]
    sorties = ["\t".join(colonnes)]
    for l in census["lignes"]:
        sorties.append(
            "\t".join(
                [
                    l.deck,
                    l.image,
                    l.porteur,
                    ",".join(str(n) for n in sorted(set(l.diapositives))),
                    str(l.pptx) if l.pptx is not None else "",
                    (l.origine or "-").replace("\t", " "),
                    l.licence,
                    l.remplacable,
                    l.statut,
                    l.preuve.replace("\t", " "),
                ]
            )
        )
    return "\n".join(sorties) + "\n"


def _noms(lignes: list[Ligne]) -> str:
    """Les noms d'un deck, en chemin relatif quand deux fichiers partagent leur nom de fichier."""
    basenoms = Counter(Path(l.image).name for l in lignes)
    return ", ".join(
        f"`{l.image if basenoms[Path(l.image).name] > 1 else Path(l.image).name}`" for l in lignes
    )


def _formater_probas(valeur: float) -> str:
    """Une probabilite lisible : trois decimales, notation scientifique quand elle est tres petite."""
    return f"{valeur:.3f}" if valeur >= 0.001 else f"{valeur:.1e}"


def _plier(texte: str, retrait: str = "", largeur: int = 96) -> list[str]:
    """Coupe une prose en lignes de largeur bornee, sans couper un bloc de code inline."""
    lignes: list[str] = []
    courante = ""
    # Une unite = une suite de caracteres non blancs, ou un bloc de code compte pour un seul
    # caractere : la ponctuation collee a un bloc (virgule, point) reste du meme cote de la coupe.
    for unite in re.findall(r"(?:`[^`]*`|[^\s`])+", texte):
        essai = f"{courante} {unite}" if courante else unite
        if courante and len(retrait) + len(essai) > largeur:
            lignes.append(retrait + courante)
            courante = unite
        else:
            courante = essai
    if courante:
        lignes.append(retrait + courante)
    return lignes


def page_markdown(census: dict[str, Any]) -> str:
    """La page de reference : methode, resume par deck, puis les listes."""
    lignes: list[Ligne] = census["lignes"]
    par_deck: dict[str, dict[str, Any]] = census["par_deck"]
    out: list[str] = []
    aj = out.append

    def aj_plie(texte: str, retrait: str = "") -> None:
        for ligne in _plier(texte, retrait):
            aj(ligne)

    def aj_puce(texte: str) -> None:
        """Une puce dont les lignes de continuation sont alignees sur le texte de la puce."""
        morceaux = _plier(texte, "  ")
        aj("- " + morceaux[0][2:])
        out.extend(morceaux[1:])

    aj("# Provenance des images des decks Slidev — census (étape 0 de #28828)")
    aj("")
    aj("REFERENCE — page **générée** : ne pas l'éditer à la main. Régénérer par")
    aj("")
    aj("```bash")
    aj("python slides/_tools/image_provenance.py")
    aj("```")
    aj("")
    aj("La table complète, une ligne par image, est dans")
    aj("[`slides-image-provenance.tsv`](slides-image-provenance.tsv) ; les jugements s'écrivent dans")
    aj("`slides/_tools/image_provenance_declarations.tsv`, que l'organe relit et refuse dès qu'une")
    aj("ligne contredit l'arbre.")
    aj("")
    aj("## Ce que mesure ce census")
    aj("")
    aj("L'univers est **l'image qu'un lecteur voit** : tout fichier d'image qu'un `slides.md`")
    aj("référence. Une image présente sur le disque mais montrée par aucun deck n'est pas une ligne")
    aj("du census ; elle est comptée par deck, pour qu'une tranche sache ce qu'elle laisse dehors.")
    aj("")
    aj("Sept colonnes, celles que l'EPIC demande :")
    aj("")
    aj("| Colonne | Mesuré ou déclaré | Ce qu'elle dit |")
    aj("|---|---|---|")
    aj("| `image`, `deck` | mesuré | le fichier et son deck |")
    aj("| `diapositive_slidev` | mesuré | les diapositives du deck qui montrent l'image |")
    aj("| `diapositive_pptx` | reconstitué | la diapositive du PPTX d'origine, quand le cumul tient |")
    aj("| `porteur` | mesuré | par quelle voie le fichier est entré dans l'arbre |")
    aj("| `origine` | déclaré | la source nommée par le deck (texte `alt`) ou par une déclaration |")
    aj("| `licence_etablie` | déclaré | `oui` seulement sur déclaration ; `non` par défaut |")
    aj("| `remplacable` | déclaré | `oui` / `non` / `nc` (non tranché), jamais déduit |")
    aj("")
    aj("## Méthode — et ce qu'elle ne mesure pas")
    aj("")
    aj("Un `img_NNN` est un **média embarqué du PPTX**, copié par le convertisseur")
    aj("`slides/_tools/pptx_to_marp.py` (retiré en #21361) depuis les médias extraits par")
    aj(f"`slide_tools.extract_images`, lors d'un seul commit, la baseline `{BASELINE_COMMIT}`")
    aj("(679 ajouts, par aucun autre commit). Cinq `img_*` au nom descriptif sont")
    aj("entrés plus tard par quatre commits (`img_pptx_52_aspirateur.png`, `img_pptx_53_belief.png`,")
    aj("`img_043_local_search.png`, `img_robot_extracted.png`, `img_ga_8queens_solution.png`) :")
    aj("l'organe les classe `nomme`, jamais `PPTX-media`. Ce n'est pas une découpe de page : aucun")
    aj("`img_*` du deck 06 ne s'apparie aux rendus `pptx-reference/` (corrélation normalisée")
    aj("maximale 0,89 sur 12 images essayées à sept échelles, pour un seuil de 0,98).")
    aj("")
    aj("La diapositive PPTX d'origine se reconstitue en cumulant les `image_count` de")
    aj("`extracted/inventory.json`. Elle n'est publiée que jusqu'au premier rang manquant sur le")
    aj("disque — un fichier retiré décale tous les suivants, et l'organe préfère ne rien dire")
    aj("plutôt que déplacer une image sur une mauvaise diapositive. Un deck est dit **certifié**")
    aj("quand il porte exactement les `total_images` rangs de son inventaire.")
    aj("")
    aj_plie(
        "**Pourquoi un deck est partiel.** Des médias sont sortis du dossier `images/` depuis la "
        f"baseline. {MESURE_SORTIS}"
    )
    partiels = [
        (deck, d["pptx_total"] - d["pptx_presents"])
        for deck, d in par_deck.items()
        if d["pptx_certifie"] is False
    ]
    if partiels:
        aj("")
        aj_plie(
            "Dans l'arbre courant, "
            + ", ".join(f"`{deck}` en manque {n}" for deck, n in partiels)
            + " : rangs annoncés par l'inventaire qu'aucun fichier `img_NNN` ne porte. `rang_manquant`"
            " mesure un retrait dans l'arbre (ou un rang jamais extrait), pas une erreur de l'organe."
        )
    aj("")
    temoin: list[TemoinDeck] = census["temoin"]
    if temoin:
        total_essais = sum(t.essais for t in temoin)
        total_touches = sum(t.touches for t in temoin)
        total_tire = sum(t.hasard_tire for t in temoin)
        aj_plie(
            "Témoin à réponse connue, rejoué par `pytest tests/test_image_provenance.py -k temoin` : "
            "un mot de contenu de l'`alt` se retrouve dans le texte de la diapositive PPTX "
            f"reconstituée **{total_touches} fois sur {total_essais} essais**, contre **{total_tire}** "
            f"pour une diapositive tirée au hasard (graine {TEMOIN_GRAINE}, {len(temoin)} decks "
            "certifiés). Sans cet écart, deux erreurs de cumul pourraient se compenser sans qu'on le "
            "voie. L'écart agrégé ne dit pas qu'il tient deck par deck :"
        )
        aj("")
        aj(
            "| Deck certifié | Essais | Touches | Hasard tiré | Hasard attendu "
            "| P(≥ ces touches) au hasard | Témoin |"
        )
        aj("|---|---|---|---|---|---|---|")
        for t in temoin:
            aj(
                f"| `{t.deck}` | {t.essais} | {t.touches} | {t.hasard_tire} | {t.hasard_attendu:.1f} "
                f"| {_formater_probas(t.valeur_p)} | {'soutient' if t.mord else 'non concluant'} |"
            )
        aj("")
        aj_plie(
            f"« Hasard tiré » est la part de chaque deck dans les {total_tire} du tirage au sort ; "
            "« hasard attendu » est l'espérance exacte du même tirage ; la colonne suivante est la "
            "probabilité d'obtenir au moins autant de touches par hasard. Le témoin **soutient** un "
            f"deck tant que cette probabilité reste au plus de {TEMOIN_SEUIL * 100:g} %."
        )
        aj("")
        non_concluants = [t for t in temoin if not t.mord]
        if non_concluants:
            aj_plie(
                "Sur "
                + ", ".join(
                    f"`{t.deck}` ({t.touches} touche{'s' if t.touches > 1 else ''} sur {t.essais} essais)"
                    for t in non_concluants
                )
                + ", le témoin est **non concluant** : la certification « PPTX » de "
                + ("ce deck" if len(non_concluants) == 1 else "ces decks")
                + " repose sur le compte des rangs, pas sur le témoin."
            )
            aj("")
    else:
        aj("Témoin à réponse connue (`pytest tests/test_image_provenance.py -k temoin`) : aucun deck")
        aj("certifié ne porte d'essai sur cet arbre.")
        aj("")
    aj("**Première piste d'origine, pour une image nommée à la main** : son commit d'entrée.")
    aj("")
    aj("```bash")
    aj("git log --diff-filter=A --format='%h %ad %s' --date=short -- slides/<deck>/<chemin>")
    aj("```")
    aj("")
    aj("C'est ainsi que les déclarations déjà versées ont été établies : les six images du deck 07")
    aj("viennent d'un seul commit, `554062be033`, qui les dit « from Wikimedia Commons » ; les deux")
    aj("QR codes d'Argumentum encodent la même URL ; le robot du deck S3 est extrait de son PPTX")
    aj("(`05cba7e95fd`). Un commit qui nomme la source établit l'origine ; il n'établit pas la")
    aj("licence par fichier, et c'est la distinction que portent les deux colonnes.")
    aj("")
    aj("**Ce que l'arbre ne porte pas** : l'auteur d'une figure et sa licence. Un média du PPTX")
    aj("peut être un schéma maison comme une figure recopiée d'un manuel ; seul un texte qui nomme")
    aj("sa source, ou une déclaration, l'établit. La colonne `origine` reste donc vide pour la")
    aj("grande majorité, et c'est la mesure, pas un oubli.")
    aj("")
    aj("## Résultat — un deck, une ligne")
    aj("")
    aj(
        "| Deck | Images référencées | Origine non établie | Origine déclarée, licence non établie "
        "| Hors EPIC | Porteurs | PPTX | Médias PPTX non montrés | Sur disque, non référencées | "
        "Retirées (déclarées) |"
    )
    aj("|---|---|---|---|---|---|---|---|---|---|")
    for deck, d in par_deck.items():
        statuts = d["statuts"]
        porteurs = ", ".join(f"{k} {v}" for k, v in d["porteurs"].items()) or "—"
        if d["pptx_certifie"] is None:
            pptx = "—"
        elif d["pptx_certifie"]:
            pptx = "certifié"
        else:
            pptx = f"partiel ({d['pptx_presents']}/{d['pptx_total']})"
        non_montres = "—" if d["pptx_non_montres"] is None else str(d["pptx_non_montres"])
        aj(
            f"| {deck} | {d['referencees']} | {statuts.get(STATUT_NON_ETABLIE, 0)} | "
            f"{statuts.get(STATUT_DECLAREE, 0)} | {statuts.get(STATUT_HORS, 0)} | {porteurs} | {pptx} | "
            f"{non_montres} | {d['non_referencees']} | {d.get('retirees_declarees', 0)} |"
        )
    total_ref = sum(d["referencees"] for d in par_deck.values())
    total_non = sum(d["statuts"].get(STATUT_NON_ETABLIE, 0) for d in par_deck.values())
    total_decl = sum(d["statuts"].get(STATUT_DECLAREE, 0) for d in par_deck.values())
    total_hors = sum(d["statuts"].get(STATUT_HORS, 0) for d in par_deck.values())
    aj("")
    aj_plie(
        f"**{total_ref} images référencées** : {total_non} d'origine non établie, {total_decl} d'origine "
        "déclarée sans licence établie, hors EPIC. Les fichiers d'image qu'aucun `slides.md` ne "
        "montre sont hors du census, comptés par deck dans la colonne "
        "« Sur disque, non référencées » du tableau."
    )
    aj("")
    non_montres = [(deck, d["pptx_non_montres"]) for deck, d in par_deck.items() if d["pptx_non_montres"]]
    if non_montres:
        plus_gros = max(non_montres, key=lambda couple: couple[1])
        aj_plie(
            f"**{sum(n for _, n in non_montres)} médias du PPTX sont sur le disque sans être montrés** "
            f"par le `slides.md` de leur deck (`{plus_gros[0]}` en porte {plus_gros[1]}) : un lecteur du "
            f"PPTX les voit, pas un lecteur du deck. Ils ont leur propre colonne et restent compris "
            "dans « sur disque, non référencées » ; l'univers des lignes est l'image montrée."
        )
        aj("")

    non_etablies: dict[str, list[Ligne]] = defaultdict(list)
    declarees: dict[str, list[Ligne]] = defaultdict(list)
    hors: dict[str, list[Ligne]] = defaultdict(list)
    for l in lignes:
        if l.statut == STATUT_NON_ETABLIE:
            non_etablies[l.deck].append(l)
        elif l.statut == STATUT_DECLAREE:
            declarees[l.deck].append(l)
        else:
            hors[l.deck].append(l)

    aj("## La liste — images dont l'origine n'est pas établie")
    aj("")
    aj("C'est elle qui ouvre les tranches. Une image en sort par une déclaration qui nomme son")
    aj("origine **et** une licence claire.")
    aj("")
    for deck in sorted(non_etablies):
        mes = non_etablies[deck]
        aj(f"### {deck} — {len(mes)} image(s)")
        aj("")
        aj(_noms(mes))
        aj("")

    aj("## Origine déclarée, licence non établie")
    aj("")
    aj("La source est nommée dans le deck ; la licence de la figure ne l'est pas. C'est le cas des")
    aj("figures d'AIMA, de Russell & Norvig, de Wikipedia : remplacer la figure par une sortie de")
    aj("carnet est souvent la seule voie, et la déclaration doit le dire.")
    aj("")
    if declarees:
        for deck in sorted(declarees):
            mes = declarees[deck]
            aj(f"### {deck} — {len(mes)} image(s)")
            aj("")
            for l in mes:
                diapo = f"diapo Slidev {','.join(str(n) for n in sorted(set(l.diapositives)))}"
                pptx = f", PPTX {l.pptx}" if l.pptx is not None else ""
                aj(f"- `{l.image}` ({diapo}{pptx}) — {l.origine}")
            aj("")
    else:
        aj("Aucune.")
        aj("")

    aj("## Hors EPIC — origine et licence établies")
    aj("")
    aj("Ces images sortent de l'EPIC : leur origine est déclarée et leur licence est établie.")
    aj("")
    if hors:
        for deck in sorted(hors):
            mes = hors[deck]
            aj(f"### {deck} — {len(mes)} image(s)")
            aj("")
            for l in mes:
                aj(f"- `{l.image}` — {l.origine} ; remplaçable : {l.remplacable}")
            aj("")
    else:
        aj("Aucune.")
        aj("")

    if census["non_resolues"]:
        aj("## Références qui ne résolvent pas")
        aj("")
        aj("Un deck cite un fichier absent de l'arbre. C'est un défaut de deck, pas une image :")
        aj("il est listé pour qu'une tranche le répare.")
        aj("")
        for deck, numero, src in census["non_resolues"]:
            aj(f"- {deck}, diapo {numero} : `{src}`")
        aj("")

    if census["distantes"]:
        aj("## Images distantes")
        aj("")
        aj("Un deck montre une image servie par un tiers. Elle n'est pas dans l'arbre, donc hors du")
        aj("census, mais sa provenance est une question de licence à part entière :")
        aj("")
        for deck, numero, src in census["distantes"]:
            aj(f"- {deck}, diapo {numero} : {src}")
        aj("")

    aj("## Frontière du census")
    aj("")
    aj("Ce qui n'est pas une ligne, et pourquoi :")
    aj("")
    aj("- les **rendus de page** `pptx-reference/slide-NNN.png` que nul `slides.md` ne montre : ce")
    aj("  sont des références de comparaison, pas du contenu de deck ;")
    aj("- les **exports** `slidev-export/` et les **captures** `screenshots/` d'un deck qui ne les")
    aj("  référence pas dans son `slides.md` ;")
    secondaires = census["sources_secondaires"]
    if secondaires:
        # Compte distinct : une image montee par deux sources secondaires d'un meme deck ne compte
        # qu'une fois, et ce n'est pas une ligne sans ligne si le ``slides.md`` de ce deck la montre.
        referencees = {(l.deck, l.image) for l in lignes}
        distinctes = {
            (s["fichier"].rsplit("/", 1)[0], image) for s in secondaires for image in s["vues"]
        }
        sans_ligne = sum(1 for couple in distinctes if couple not in referencees)
        incluses = [s["fichier"] for s in secondaires if s["incluse"]]
        aj_puce(
            "les **sources `deck-*.md`** d'un deck multi-fichiers, l'énumération ne lisant que "
            f"`slides.md` : {len(secondaires)} source{'s' if len(secondaires) > 1 else ''} de ce nom "
            "sont hors census."
        )
        if distinctes:
            par_source = ", ".join(
                f"`{s['fichier']}` {len(s['vues'])}" for s in secondaires if s["vues"]
            )
            aj_plie(
                f"Elles montrent {len(distinctes)} image{'s' if len(distinctes) > 1 else ''} "
                f"distincte{'s' if len(distinctes) > 1 else ''} ({par_source}), dont {sans_ligne} "
                "sans ligne — les autres sont déjà montrées par le `slides.md` de leur deck.",
                "  ",
            )
        else:
            aj("  Aucune ne montre d'image.")
        if incluses:
            aj_plie(
                "Sont incluses par un `src:` d'un `slides.md`, donc montrées au lecteur sans ligne "
                f"pour autant : {', '.join(f'`{f}`' for f in incluses)}.",
                "  ",
            )
        else:
            aj_plie(
                "Aucune n'est incluse par un `src:` d'un `slides.md` : ce ne sont pas des images "
                "qu'un lecteur voit, et elles entrent dans le census le jour où une source les inclut.",
                "  ",
            )
    aj("")
    aj("Reprise : `python slides/_tools/image_provenance.py --check` sort en 1 si cette page ou la")
    aj("table ont dérivé de ce que l'organe produit.")
    return "\n".join(out) + "\n"


def _ecrire(chemin: Path, texte: str) -> None:
    chemin.parent.mkdir(parents=True, exist_ok=True)
    with chemin.open("w", encoding="utf-8", newline="\n") as f:
        f.write(texte)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Census de provenance des images des decks Slidev.")
    ap.add_argument("--check", action="store_true", help="compare aux fichiers committes, exit 1 sur derive")
    ap.add_argument("--json", action="store_true", help="verdict machine sur la sortie standard")
    ap.add_argument("--repo-root", type=Path, default=REPO_ROOT, help="racine du depot")
    ap.add_argument(
        "--declarations", type=Path, default=None, help="fichier de declarations (defaut : celui du depot)"
    )
    args = ap.parse_args(argv)

    racine = args.repo_root.resolve()
    declarations = args.declarations if args.declarations is not None else racine / DECLARATIONS
    try:
        census = recenser(racine / "slides", declarations)
    except ErreurDeclarations as erreur:
        print(f"DECLARATIONS-INVALIDES : {erreur}", file=sys.stderr)
        return 2

    md = page_markdown(census)
    tsv = table_tsv(census)
    cibles = [(racine / PAGE_MD, md), (racine / PAGE_TSV, tsv)]

    if args.check:
        derivees = []
        for chemin, attendu in cibles:
            if not chemin.is_file():
                derivees.append(f"{chemin} : absent")
            elif chemin.read_text(encoding="utf-8") != attendu:
                derivees.append(f"{chemin} : different de ce que l'organe produit")
        if derivees:
            for ligne in derivees:
                print(f"DERIVE : {ligne}", file=sys.stderr)
            return 1
        if args.json:
            print(json.dumps({"verdict": "A-JOUR", "lignes": len(census["lignes"])}, ensure_ascii=False))
        else:
            print(f"A-JOUR : {len(census['lignes'])} images referencees, page et table identiques")
        return 0

    for chemin, texte in cibles:
        _ecrire(chemin, texte)
    if args.json:
        print(
            json.dumps(
                {
                    "verdict": "ECRIT",
                    "lignes": len(census["lignes"]),
                    "par_deck": {
                        deck: {k: d[k] for k in ("referencees", "non_referencees", "pptx_certifie")}
                        for deck, d in census["par_deck"].items()
                    },
                    "non_resolues": len(census["non_resolues"]),
                    "distantes": len(census["distantes"]),
                    "declarations": census["declarations"],
                },
                ensure_ascii=False,
                indent=2,
            )
        )
    else:
        print(f"ECRIT : {PAGE_MD} et {PAGE_TSV} ({len(census['lignes'])} images referencees)")
        if census["non_resolues"]:
            print(f"  {len(census['non_resolues'])} references non resolues (listees dans la page)")
        if census["distantes"]:
            print(f"  {len(census['distantes'])} images distantes (listees dans la page)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
