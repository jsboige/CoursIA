"""distillation_archival_verdict.py — couche PURE de verdict d'ordre d'archivage.

Tranche T7 de #26364 : la decision mecanique de
``scripts/audit/check_distillation_archival_order.py`` (877 lignes) est sortie
dans ce module neuf, pour etre testee seule et sans instrument.

Ce que ce module recoit et rend :

  * il recoit du TEXTE (corps de PR, de fil, commentaires, noms de fichiers) ou
    des STRUCTURES deja lues (index basename -> chemin, dates, listes de
    citations) ;
  * il rend des structures : jetons, scores, listes de sources resolues,
    verdicts, tableau markdown.

Il est PUR : aucune lecture de fichier, aucun appel reseau, aucune ecriture,
aucun code de sortie, aucune lecture de l'horloge, aucune journalisation,
aucun ``print``. Le seul acces au systeme de fichiers du depot reste dans
l'organe, qui mesure et delegue ici la decision : ``indexer_gisement`` fait le
parcours disque et confie la construction de l'index a ``indexer_chemins``.

Les constantes de verdict et les seuils vivent ici, et l'organe les reexporte
sous les memes noms : son espace de noms ne change pas.
"""

from __future__ import annotations

import re
import unicodedata
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Any, Iterable, Sequence

TOLERANCE_S = 180
SEUIL_TITRE = 0.60

CONFORME = "CONFORME"
ECART_ORDRE = "ECART_ORDRE"
SOURCE_ABSENTE = "SOURCE_ABSENTE"
INDETERMINE = "INDETERMINE"
UMBRELLE = "UMBRELLE"

# Au-dela de ce nombre de papiers cites par le SEUL fil de l'issue, l'issue est
# un conteneur (audit, EPIC) et non un livrable : la paire ne mesure rien.
MAX_SOURCES_LIVRABLE = 6


# --------------------------------------------------------------------------
# Normalisation de texte
# --------------------------------------------------------------------------

def normaliser(texte: str) -> str:
    """Minuscule, sans accents, separateurs unifies.

    « Trèfle knots » et « trefle-knots » doivent produire les memes jetons :
    les noms de fichiers du gisement et les titres d'issues ne s'accordent ni
    sur les accents ni sur les separateurs.
    """
    if not texte:
        return ""
    decompose = unicodedata.normalize("NFKD", texte)
    sans_accent = "".join(c for c in decompose if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]+", " ", sans_accent.lower()).strip()


def jetons(texte: str) -> set[str]:
    """Jetons significatifs : au moins 3 caracteres, hors connecteurs."""
    vides = {"the", "and", "les", "des", "une", "par", "pour", "sur", "dans", "avec", "pdf"}
    return {j for j in normaliser(texte).split() if len(j) >= 3 and j not in vides}


def score_titre(nom_fichier: str, titre: str) -> float:
    """Recouvrement du titre par les jetons du nom de fichier, dans [0, 1].

    Asymetrique a dessein : on demande « le titre est-il dans ce nom de
    fichier », pas l'inverse — un nom de fichier porte en plus des auteurs et
    une annee, qu'un titre n'a pas.
    """
    jetons_titre = jetons(titre)
    if not jetons_titre:
        return 0.0
    return len(jetons_titre & jetons(nom_fichier)) / len(jetons_titre)


# --------------------------------------------------------------------------
# Resolution de la source
# --------------------------------------------------------------------------

_RE_PDF = re.compile(r"\.pdf\b", re.IGNORECASE)
# Delimitatifs de PROSE. Ni les parentheses ni les crochets n'y figurent : les
# noms du gisement en contiennent (« … (arXiv 2609.14555).pdf »), et les
# traiter comme des delimiteurs reduisait la citation a « .pdf » — mesure sur
# #21875, ou les deux papiers de l'issue devenaient introuvables.
_DELIMITANTS = set("`\"'<>|*;!?=\n\r\t")
_LONGUEUR_MAX_CITATION = 240


def extraire_chemins_pdf(textes: Iterable[str]) -> list[str]:
    r"""Citations de PDF dans des corps de texte, basename garde, dedoublonnees.

    Les noms de fichiers du gisement contiennent des **espaces**
    (« 2026 - Michael and Kenta - Trefoil knots in algebraic geometry.pdf ») :
    un motif ``[^\s]+\.pdf`` ne capturait que « Trefoil.pdf », et
    l'appariement exact echouait. On procede donc a l'envers — on cherche
    ``.pdf`` et on **remonte** a gauche tant que le caractere appartient au nom
    (espaces et separateurs de chemin compris), en s'arretant sur le premier
    delimitatif de prose (backtick, guillemet, parenthese, ponctuation forte).

    Une citation en prose nue (« voir Sona Technical Report.pdf ») garde son
    preambule : c'est la **resolution** qui l'absorbe par couverture de jetons,
    pas l'extraction qui devine ou commence le nom.
    """
    vus: dict[str, None] = {}
    for texte in textes:
        texte = texte or ""
        for m in _RE_PDF.finditer(texte):
            fin = m.end()
            debut = m.start()
            while (
                debut > 0
                and (fin - debut) < _LONGUEUR_MAX_CITATION
                and texte[debut - 1] not in _DELIMITANTS
            ):
                debut -= 1
            brut = texte[debut:fin].strip()
            if not brut:
                continue
            nom = re.split(r"[\\/]", brut)[-1].strip()
            # Une citation reduite a « .pdf » ne porte aucun nom : la garder
            # ferait echouer l'appariement exact ET le repli elide, donc
            # fabriquerait un SOURCE_ABSENTE a partir de rien.
            if nom and jetons(nom) and nom.lower() not in {v.lower() for v in vus}:
                vus[nom] = None
    return list(vus)


def indexer_chemins(chemins: Iterable[str | Path]) -> dict[str, Path]:
    """Index basename normalise -> chemin, a partir de chemins DEJA lus.

    Coeur pur de ``indexer_gisement`` : le parcours disque reste dans
    l'organe, qui passe ici la liste des PDF trouves.
    """
    index: dict[str, Path] = {}
    for chemin in chemins:
        p = chemin if isinstance(chemin, Path) else Path(chemin)
        index.setdefault(normaliser(p.stem), p)
    return index


def _sans_suffixe(texte: str) -> str:
    """Cle d'appariement d'une citation : normalisee, sans le ``.pdf`` final."""
    return re.sub(r"\s*pdf$", "", normaliser(texte)).strip()


def _couverture(reference: Iterable[str], cible: set[str]) -> float:
    """Part des jetons de ``reference`` presents dans ``cible``."""
    jetons_reference = set(reference)
    if not jetons_reference:
        return 0.0
    return len(jetons_reference & cible) / len(jetons_reference)


def resoudre_sources(
    index: dict[str, Path],
    chemins_cites: Sequence[str],
    titre: str = "",
    seuil: float = SEUIL_TITRE,
    min_jetons: int = 3,
    limite: int = 4,
) -> list[dict[str, Any]]:
    """Toutes les sources citees resolues, du plus sur au plus faible.

    Trois regimes, du plus sur au plus faible, et chacun s'arrete des qu'il a
    rendu quelque chose :

    1. **nom_cite** — la citation normalisee est exactement une cle du gisement.
       Toutes les exactes sont rendues : une distillation en deux parties cite
       legitimement deux papiers (#21875) ;
    2. **nom_cite** (elision) — un fil cite tantot le chemin complet, tantot le
       seul titre du fichier : on compare par **couverture de jetons** dans les
       deux sens. Le sens inverse rattrape un chemin absolu (le nom du fichier
       est dedans) ; le sens direct rattrape une citation qui a laisse tomber
       l'annee et les auteurs. Une citation de moins de ``min_jetons`` jetons ne
       passe **jamais** par ce regime : un ``report.pdf`` generique apparierait
       n'importe quoi ;
    3. **titre** — repli declare, pour les fils qui ne nomment jamais le
       fichier. Une absence obtenue par ce repli ne se lit donc pas comme un
       nom cite introuvable, et le rapport le dit.
    """
    exactes: list[dict[str, Any]] = []
    vus: set[str] = set()
    for cite in chemins_cites:
        chemin = index.get(_sans_suffixe(cite))
        if chemin is not None and str(chemin) not in vus:
            vus.add(str(chemin))
            exactes.append({"methode": "nom_cite", "chemin": str(chemin), "score": 1.0})
    if exactes:
        return exactes[:limite]

    scores: dict[str, tuple[float, str]] = {}
    for cite in chemins_cites:
        jetons_cite = jetons(cite)
        if len(jetons_cite) < min_jetons:
            continue
        for cle, chemin in index.items():
            jetons_cle = jetons(cle)
            score = max(
                _couverture(jetons_cite, jetons_cle),
                _couverture(jetons_cle, jetons_cite),
            )
            if score >= seuil and score > scores.get(str(chemin), (0.0, ""))[0]:
                scores[str(chemin)] = (score, "nom_cite")
    if scores:
        retenues = sorted(scores.items(), key=lambda kv: -kv[1][0])[:limite]
        return [{"methode": m, "chemin": c, "score": round(s, 3)} for c, (s, m) in retenues]

    if titre:
        scores = {}
        for cle, chemin in index.items():
            score = score_titre(cle, titre)
            if score >= seuil:
                scores[str(chemin)] = (score, "titre")
        if scores:
            retenues = sorted(scores.items(), key=lambda kv: -kv[1][0])[:limite]
            return [{"methode": m, "chemin": c, "score": round(s, 3)} for c, (s, m) in retenues]
    return []


def resoudre_source(
    index: dict[str, Path],
    chemins_cites: Sequence[str],
    titre: str = "",
    seuil: float = SEUIL_TITRE,
    min_jetons: int = 3,
) -> dict[str, Any]:
    """Meilleure source unique, ou un verdict d'absence declare.

    Enveloppe de :func:`resoudre_sources` pour les appels qui n'ont besoin que
    d'une reponse binaire — et pour dire par quelle methode l'absence a ete
    etablie.
    """
    trouvees = resoudre_sources(index, chemins_cites, titre=titre, seuil=seuil, min_jetons=min_jetons)
    if trouvees:
        return {"trouvee": True, **trouvees[0]}
    methode = "titre" if titre else "aucune"
    meilleur = 0.0
    for cle in index:
        meilleur = max(meilleur, score_titre(cle, titre) if titre else 0.0)
    return {"trouvee": False, "methode": methode, "chemin": None, "score": round(meilleur, 3)}


# --------------------------------------------------------------------------
# Dates
# --------------------------------------------------------------------------

_RE_ISO = re.compile(r"(\d{4}-\d{2}-\d{2})[T ](\d{2}:\d{2})(?::(\d{2}))?\s*(Z|[+-]\d{2}:?\d{2})?")


def date_iso(valeur: str) -> datetime | None:
    """Parse une date ISO (suffixe ``Z`` compris) en datetime UTC conscient.

    Une date sans fuseau est refusee : la supposer locale est exactement le
    « faux skew cross-clock » qui fait conclure a un ecart d'ordre inexistant.
    """
    if not valeur:
        return None
    m = _RE_ISO.search(valeur)
    if not m:
        return None
    jour, heure, seconde, fuseau = m.groups()
    if fuseau is None:
        return None
    if fuseau == "Z":
        decalage = timedelta(0)
    else:
        signe = 1 if fuseau[0] == "+" else -1
        brut = fuseau[1:].replace(":", "")
        decalage = signe * timedelta(hours=int(brut[:2]), minutes=int(brut[2:4]))
    try:
        naif = datetime.fromisoformat(f"{jour}T{heure}:{seconde or '00'}")
    except ValueError:
        return None
    return naif.replace(tzinfo=timezone(decalage)).astimezone(timezone.utc)


# --------------------------------------------------------------------------
# Classement
# --------------------------------------------------------------------------

def classer(
    premier_commit: datetime | None,
    archivage: datetime | None,
    source_trouvee: bool,
    tolerance_s: int = TOLERANCE_S,
) -> str:
    """Verdict mecanique d'une paire (livrable, source).

    L'ordre de priorite n'est pas neutre : une source absente est un defaut
    **plus fort** qu'un ecart d'ordre (le livrable est ecrit sans source du
    tout), et il reste vrai meme quand les dates manquent. On le tranche donc
    en premier.
    """
    if not source_trouvee:
        return SOURCE_ABSENTE
    if premier_commit is None or archivage is None:
        return INDETERMINE
    if premier_commit.tzinfo is None:
        premier_commit = premier_commit.replace(tzinfo=timezone.utc)
    if archivage.tzinfo is None:
        archivage = archivage.replace(tzinfo=timezone.utc)
    if (archivage - premier_commit).total_seconds() > tolerance_s:
        return ECART_ORDRE
    return CONFORME


def classer_sources(
    premier_commit: datetime | None,
    datations: Sequence[tuple[datetime | None, str]],
    tolerance_s: int = TOLERANCE_S,
) -> str:
    """Verdict d'une paire dont le livrable cite **plusieurs** sources.

    Une distillation en deux parties doit trouver **ses deux** papiers en place :
    l'ordre est bon quand la **plus tardive** des archives precede le commit.
    Une seule source non datable ne suffit pas a acquitter — et ne suffit pas
    non plus a accuser : si une autre source prouve l'ecart, l'ecart est etabli.
    """
    if not datations:
        return SOURCE_ABSENTE
    ecart = False
    dates: list[datetime] = []
    for date, _provenance in datations:
        if date is None:
            continue
        dates.append(date)
    if premier_commit is None or not dates:
        return INDETERMINE
    if premier_commit.tzinfo is None:
        premier_commit = premier_commit.replace(tzinfo=timezone.utc)
    for date in dates:
        if (date - premier_commit).total_seconds() > tolerance_s:
            ecart = True
    if ecart:
        return ECART_ORDRE
    return CONFORME if len(dates) == len(datations) else INDETERMINE


# --------------------------------------------------------------------------
# Rapport
# --------------------------------------------------------------------------

def _iso(valeur: datetime | None) -> str | None:
    if valeur is None:
        return None
    return valeur.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def rendre_rapport(mesures: Sequence[Any]) -> str:
    """Tableau des verdicts, en markdown — la forme attendue par l'issue."""
    ordre = [SOURCE_ABSENTE, ECART_ORDRE, INDETERMINE, UMBRELLE, CONFORME]
    compte = {v: sum(1 for m in mesures if m.verdict == v) for v in ordre}
    lignes = [
        f"paires mesurees : {len(mesures)}",
        "  " + " · ".join(f"{v} {compte[v]}" for v in ordre),
        "",
        "| PR | issue | verdict | 1er commit | archivage | provenance | origine | source |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for m in sorted(mesures, key=lambda x: (ordre.index(x.verdict), x.pr or 0)):
        if m.sources:
            source_court = " ; ".join(Path(s["chemin"]).name for s in m.sources)
            if len(m.sources) > 1:
                source_court = f"{len(m.sources)} papiers : {source_court}"
        else:
            source_court = f"— ({m.source.get('methode')}, score {m.source.get('score')})"
        lignes.append(
            f"| #{m.pr} | #{m.issue} | **{m.verdict}** | {_iso(m.premier_commit) or '?'} "
            f"| {_iso(m.archivage) or '?'} | {m.archivage_provenance} | {m.origine_source} | {source_court} |"
        )
    return "\n".join(lignes)
