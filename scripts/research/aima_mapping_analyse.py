"""Couche d'analyse et d'appariement des tables des matieres AIMA (#26364, T7).

scripts/research/aima_mapping.py fait deux choses que la refonte separe :

* la MESURE -- ouvrir les PDF, y couper la table des matieres, verifier
  qu'une ancre tombe sur une page, ecrire les CSV et les rapports ;
* la DECISION -- normaliser un titre, classer une entree, apparier les
  sections et les chapitres des deux editions, construire la couverture du
  parcours, dire ce qui depasse le livre.

Ce module porte la DECISION, et rien d'autre : il est PUR. Il recoit du
texte ou des structures deja lues (l'outline d'un PDF, des lignes de table
des matieres, des lignes de CSV, des phases deja analysees) et rend des
structures. Aucune lecture de fichier, aucun appel reseau, aucune ecriture,
aucun code de sortie, aucune lecture de l'horloge, aucune journalisation,
aucun print.

Les couples impurs (extract_3e, parse_4e_toc, verify_3e, anchor_4e,
verify_4e, _find_part_in_printed_toc) restent dans l'organe : c'est lui qui
ouvre le PDF et mesure ; les coeurs purs de extract_3e et de parse_4e_toc
sont ici (extract_3e_entries, parse_4e_toc_lines).

L'organe re-expose les noms extraits dans son propre espace de noms : le
contrat observable de aima_mapping ne change pas.
"""
from __future__ import annotations

import difflib
import re
from dataclasses import dataclass, field

RE_CHAPTER = re.compile(r"^(\d+(?:\.\d+)*)\s+(\S.*?)\s+(\d+)$")
RE_PART = re.compile(r"^([IVX]+)\s+(\S.*)$")
RE_APPENDIX_SECTION = re.compile(r"^([A-Z]\.\d+)\s+(\S.*?)\s+(\d+)$")
RE_APPENDIX = re.compile(r"^([A-Z])(?:\s+(\S.*?)\s+(\d+))?$")
RE_FRONT = re.compile(r"^(Summary|Bibliographical and Historical Notes|References|Index)\b")
RE_BACKMATTER = re.compile(r"^(Summary|Bibliographical and Historical Notes)\s+(\d+)$")
RE_INDEX_ENTRY = re.compile(r"^[A-Z]$")

RE_LINK = re.compile(r"\[`?([^\]`]+)`?\]\(([^)]+)\)")

FRONT_MATTER = {
    "Cover", "Title Page", "Copyright", "Contents", "Preface", "Foreword",
    "Acknowledgments", "Index", "Exercises", "Bibliography",
}

STOPWORDS = {"and", "or", "the", "of", "in", "a", "to", "for", "notes", "exercises",
             "summary", "bibliographical", "historical"}

# marqueurs que le parcours pose lui-meme sur ce qui depasse le livre
BEYOND_MARKERS = ("au-delà d'AIMA", "au-dela d'AIMA", "hors AIMA", "propre au dépôt")

# marqueurs d'une REREADURE : le passage reste rattache a un chapitre du livre,
# mais il est relu par le depot dans ses termes modernes. Ce n'est pas un
# depassement du livre ; c'est une adaptation. La distinction est portee par la
# nature du marqueur, parce que la question « qu'est-ce qui depasse le livre »
# ne se confond pas avec « qu'est-ce qui a ete relu ».
JONCTION_MARKERS = ("ce qu'AIMA appelait", "la jonction moderne")

def _norm(text: str) -> str:
    out = text.replace("\ufb01", "fi").replace("\ufb02", "fl")
    out = out.replace("\u2019", "'").replace("\u2018", "'")
    out = out.replace("\u2013", "-").replace("\u2014", "-").replace("\x00", " ")
    return re.sub(r"\s+", " ", out).strip().lower()

def _tokens(text: str) -> list[str]:
    return [t for t in re.findall(r"[a-z0-9']+", _norm(text)) if len(t) > 2 and t not in STOPWORDS]

def _title_on_page(page_text: str, title: str, number: str = "") -> bool:
    hay = _norm(page_text)
    needle = _norm(title)
    if needle and needle in hay:
        return True
    if needle and needle.replace(" ", "") in hay.replace(" ", ""):
        return True
    toks = _tokens(title)
    if toks:
        return all(tok in hay for tok in toks)
    first_word = re.sub(r"[^a-z0-9 ]", "", _norm(title).split(" ")[0])
    if not first_word:
        return False
    if number and number in hay:
        return first_word in hay
    return first_word in hay

@dataclass
class Entry:
    kind: str
    number: str
    title: str
    printed_page: str = ""
    pdf_page: str = ""
    verified: bool = False
    chapter: str = ""
    notes: list = field(default_factory=list)

def extract_3e_entries(outline: list[tuple[int, str, int]]) -> list[Entry]:
    """Entrees de la 3e edition, construites depuis l'outline PDF deja lu.

    L'outline est la suite de triplets (niveau, titre, page) que doc.get_toc()
    rend : la lecture du PDF reste dans l'organe, la decision de classement
    des entrees est ici.
    """
    entries: list[Entry] = []
    current_chapter = ""
    for level, title, page in outline:
        title = re.sub(r"\s+", " ", title.replace("\x00", " ")).strip()
        if not title or title in FRONT_MATTER:
            continue
        if level == 1 and RE_INDEX_ENTRY.match(title):
            continue
        m = re.match(r"^(\d+(?:\.\d+)*)\s+(.*)$", title)
        if m:
            number, rest = m.group(1), m.group(2)
            kind = "chapter" if "." not in number else "section"
            if kind == "section" and rest.startswith("Summary, Bibliographical"):
                # la 3e agrege en une seule section de fin de chapitre le
                # sommaire, les notes et les exercices ; la 4e les liste a part.
                kind = "backmatter"
            if kind == "chapter":
                current_chapter = number
            entries.append(Entry(kind=kind, number=number, title=rest,
                                 pdf_page=str(page), chapter=current_chapter))
        elif re.match(r"^[IVX]+:", title):
            entries.append(Entry(kind="part", number=title.split(":")[0].strip(),
                                 title=title.split(":", 1)[1].strip(), pdf_page=str(page)))
    return entries

def parse_4e_toc_lines(lines: list[str]) -> list[Entry]:
    """Entrees de la 4e edition, analysees depuis les lignes de la table imprimee.

    Les lignes arrivent deja lues et decoupees par l'organe (pages 16 a 26 du
    PDF) : ce module ne fait que reconnaitre les formes d'entree.
    """
    entries: list[Entry] = []
    current_chapter = ""
    for line in lines:
        if RE_FRONT.match(line):
            m = RE_BACKMATTER.match(line)
            if m:
                entries.append(Entry(kind="backmatter", number="",
                                     title=m.group(1), printed_page=m.group(2)))
            continue
        m = RE_CHAPTER.match(line)
        if m:
            number, title, page = m.group(1), m.group(2), m.group(3)
            kind = "chapter" if "." not in number else "section"
            if kind == "chapter":
                current_chapter = number
            entries.append(Entry(kind=kind, number=number, title=title,
                                 printed_page=page, chapter=current_chapter))
            continue
        m = RE_APPENDIX_SECTION.match(line)
        if m:
            entries.append(Entry(kind="appendix_section", number=m.group(1),
                                 title=m.group(2), printed_page=m.group(3)))
            continue
        m = RE_APPENDIX.match(line)
        if m:
            entries.append(Entry(kind="appendix", number=m.group(1),
                                 title=(m.group(2) or "").strip(),
                                 printed_page=m.group(3) or ""))
            continue
        m = RE_PART.match(line)
        if m:
            entries.append(Entry(kind="part", number=m.group(1), title=m.group(2).strip()))
    return entries

def _match_forms(entry: Entry) -> set[str]:
    title = _norm(entry.title)
    number = _norm(entry.number)
    forms = {title}
    if number:
        forms.add(f"{number} {title}")
    if entry.kind == "part":
        forms.add(f"part {number} {title}")
    return forms

TOC_FIELDS = ["edition", "kind", "number", "title", "printed_page", "pdf_page", "verified", "notes"]

def _rows_of(edition: str, entries: list[Entry]) -> list[dict]:
    return [{
        "edition": edition,
        "kind": e.kind,
        "number": e.number,
        "title": e.title,
        "printed_page": e.printed_page,
        "pdf_page": e.pdf_page,
        "verified": "oui" if e.verified else "non",
        "notes": "; ".join(e.notes),
    } for e in entries]

@dataclass
class Step:
    number: int
    phase: str
    notebooks: list[str]
    text: str
    competences: list[str] = field(default_factory=list)
    hors_livre: str = ""   # extrait du texte qui marque ce qui depasse le livre
    jonction: str = ""    # extrait du texte qui marque une relecture moderne

@dataclass
class Phase:
    label: str          # "Phase 3" ou "Épilogue"
    number: str         # "3" ou ""
    title: str
    aima_ref: str       # texte brut de la reference AIMA, "" si absente
    chapters: list[str] # numeros de chapitres cites (numerotation de l'edition de reference)
    beyond: str         # part de la reference qui sort du livre
    steps: list[Step] = field(default_factory=list)

def _notebooks_in(text: str) -> list[str]:
    found = []
    for label, target in RE_LINK.findall(text):
        if label.endswith(".ipynb") or target.rstrip("/").endswith(".ipynb") or "/" in label:
            found.append(label)
    return found

def _hors_livre_in(text: str) -> str:
    """Extrait de l'etape ce qui depasse le livre : le parcours le marque lui-meme
    (« hors AIMA », « au-dela d'AIMA », « propre au depot »).

    Le marqueur peut etre coupe par un retour a la ligne (le parcours replie ses
    lignes), la recherche se fait donc sur le texte plat, et l'extrait rendu est
    la phrase qui porte le marqueur.
    """
    return _extract_marker(text, BEYOND_MARKERS)

def _jonction_in(text: str) -> str:
    """Extrait de l'etape ce que le parcours a RELU dans ses termes modernes."""
    return _extract_marker(text, JONCTION_MARKERS)

def _extract_marker(text: str, markers) -> str:
    plat = re.sub(r"\s+", " ", text).strip()
    for marker in markers:
        pos = plat.find(marker)
        if pos < 0:
            continue
        start = plat.rfind(" — ", 0, pos)
        start = start + 3 if start >= 0 else max(0, pos - 60)
        return plat[start:_sentence_end(plat, pos)].strip(" ,;")
    return ""

ABREVIATIONS = {"ch", "chap", "cf", "n", "no", "fig", "p"}

def _sentence_end(plat: str, pos: int) -> int:
    """Index de la fin de la phrase qui porte le marqueur. Un point suivi d'un
    espace ne clot pas la phrase si le mot qui le precede est une abreviation
    (« AIMA ch. 16 »)."""
    cursor = pos
    while True:
        found = plat.find(". ", cursor)
        if found < 0:
            return len(plat)
        word = re.search(r"([A-Za-zÀ-ÿ]+)\.$", plat[:found + 1])
        if word and word.group(1).lower() in ABREVIATIONS:
            cursor = found + 2
            continue
        return found + 1

def match_chapters(correspondance: list[dict], toc_3e: list[dict],
                   toc_4e: list[dict]) -> dict[str, dict]:
    """Apparie les chapitres des deux editions par les sections communes.

    L'appariement n'utilise **pas** la memoire ni une similitude de titres : il se
    compte. Pour chaque chapitre de la 4e, on regarde quel chapitre de la 3e porte le
    plus de sections de meme titre ; l'appariement est retenu s'il est supported par au
    moins deux sections communes et par une part suficiente des sections du chapitre.
    Un chapitre sans pendant reste non apparie : l'ecart est declare, pas comble.
    """
    sections_4e_par_chapitre: dict[str, int] = {}
    for row in toc_4e:
        if row["kind"] == "section":
            chapitre = _chapter_of(row)
            sections_4e_par_chapitre[chapitre] = sections_4e_par_chapitre.get(chapitre, 0) + 1

    votes: dict[str, dict[str, int]] = {}
    for row in correspondance:
        if row["statut"] not in ("commun", "renomme"):
            continue
        votes.setdefault(row["chapitre_4e"], {})
        votes[row["chapitre_4e"]][row["chapitre_3e"]] = \
            votes[row["chapitre_4e"]].get(row["chapitre_3e"], 0) + 1

    scored = []
    for chapitre_4e, candidats in votes.items():
        total_4e = sections_4e_par_chapitre.get(chapitre_4e, 0)
        for chapitre_3e, communes in candidats.items():
            ratio = communes / total_4e if total_4e else 0.0
            scored.append((communes, ratio, chapitre_4e, chapitre_3e))
    scored.sort(key=lambda item: (item[0], item[1]), reverse=True)

    mapping: dict[str, dict] = {}
    used_3e: set[str] = set()
    for communes, ratio, chapitre_4e, chapitre_3e in scored:
        if chapitre_4e in mapping or chapitre_3e in used_3e:
            continue
        if communes < 2 or ratio < 0.25:
            continue
        mapping[chapitre_4e] = {"chapitre_3e": chapitre_3e, "chapitres_3e": [chapitre_3e],
                                 "sections_communes": communes, "ratio": round(ratio, 3),
                                 "origine": "vote", "motif": ""}
        used_3e.add(chapitre_3e)

    # correspondance declaree : elle prime sur le vote pour le chapitre qu'elle
    # decrit (l'edition a fusionne, scinde ou renomme des chapitres). Un meme
    # chapitre 3e peut alimenter plusieurs chapitres 4e : c'est une scission.
    for chapitre_4e, chapitres_3e, motif in CORRESPONDANCE_CHAPITRES_DECLAREE:
        mapping.pop(chapitre_4e, None)
        communes = sum(1 for row in correspondance
                       if row["chapitre_4e"] == chapitre_4e
                       and row["chapitre_3e"] in chapitres_3e
                       and row["statut"] != "absent_de_la_3e")
        mapping[chapitre_4e] = {
            "chapitre_3e": chapitres_3e[0] if chapitres_3e else "",
            "chapitres_3e": list(chapitres_3e),
            "sections_communes": communes,
            "ratio": 0.0,
            "origine": "declare",
            "motif": motif,
        }
    return mapping

def _chapter_of(row: dict) -> str:
    """Chapitre parent d'une section, deduit de son numero (« 3.1 » -> « 3 »)."""
    return row["number"].split(".")[0]

TITRES_GENERIQUES = {
    "state of the art", "applications", "generalization", "introduction",
    "summary", "overview", "conclusion", "references", "exercises",
    "learning algorithms", "notes", "bibliography", "agents",
}

RENOMMAGES_DECLARES: list[tuple[str, str, str]] = [
    # (numero 3e, numero 4e, motif) — appariement declare a la main, lisible et
    # verifiable dans les CSV : chaque ligne porte le titre et la page PDF des deux
    # cotes. Un renommage n'est pas un rapprochement calcule : c'est une decision
    # d'edition, signalee comme telle.
    ("4.4", "4.4", "reformulation : « Searching with Partial Observations » devient "
                   "« Search in Partially Observable Environments »"),
    ("5.1", "5.1", "reformulation : « Games » devient « Game Theory »"),
    ("5.3", "5.3", "reformulation : « Alpha-Beta Pruning » devient "
                   "« Heuristic Alpha-Beta Tree Search »"),
    ("5.7", "5.7", "reformulation : « State-of-the-Art Game Programs » devient "
                   "« Limitations of Game Search Algorithms »"),
    ("9.2", "9.2", "reformulation : « Unification and Lifting » devient "
                   "« Unification and First-Order Inference »"),
    ("12.4", "10.4", "reformulation : « Mental Events and Mental Objects » devient "
                    "« Mental Objects and Modal Logic »"),
    ("10.1", "11.1", "renommage et deplacement : « Definition of Classical Planning » "
                    "passe du ch. 10 au ch. 11 de la 4e"),
    ("10.2", "11.2", "renommage : « Algorithms for Planning as State-Space Search » "
                    "devient « Algorithms for Classical Planning »"),
    ("10.5", "11.7", "renommage et deplacement : « Analysis of Planning Approaches » "
                    "passe du ch. 10 au ch. 11 de la 4e"),
    ("11.1", "11.6", "renommage et deplacement : « Time, Schedules, and Resources » "
                    "passe du ch. 11 au ch. 11 de la 4e (chapters fusionnes)"),
    ("11.2", "11.4", "renommage et deplacement : « Hierarchical Planning » passe du "
                    "ch. 11 au ch. 11 de la 4e (chapters fusionnes)"),
    ("11.3", "11.5", "renommage et deplacement : « Planning and Acting in "
                    "Nondeterministic Domains » passe du ch. 11 au ch. 11 de la 4e "
                    "(chapters fusionnes)"),
    ("17.5", "18.2", "reformulation : « Decisions with Multiple Agents: Game Theory » "
                    "devient « Non-Cooperative Game Theory », dans un chapitre "
                    "multiagent propre a la 4e"),
    ("17.6", "18.3", "reformulation : « Mechanism Design » devient "
                    "« Cooperative Game Theory »"),
    ("18.4", "19.4", "reformulation : « Evaluating and Choosing the Best Hypothesis » "
                    "devient « Model Selection and Optimization »"),
    ("18.6", "19.6", "reformulation : « Regression and Classification with Linear "
                    "Models » devient « Linear Regression and Classification »"),
    ("18.11", "19.9", "reformulation : « Practical Machine Learning » devient "
                     "« Developing Machine Learning Systems »"),
    ("21.1", "22.1", "reformulation : « Introduction » (RL) devient "
                     "« Learning from Rewards »"),
    ("22.2", "23.6", "regroupement : « Text Classification » entre dans "
                     "« Natural Language Tasks » de la 4e"),
    ("22.3", "23.6", "regroupement : « Information Retrieval » entre dans "
                     "« Natural Language Tasks » de la 4e"),
    ("22.4", "23.6", "regroupement : « Information Extraction » entre dans "
                     "« Natural Language Tasks » de la 4e"),
    ("23.1", "23.2", "reformulation : « Phrase Structure Grammars » devient "
                     "« Grammar »"),
    ("23.2", "23.3", "reformulation : « Syntactic Analysis (Parsing) » devient "
                     "« Parsing »"),
    ("23.3", "23.4", "reformulation : « Augmented Grammars and Semantic Interpretation » "
                     "devient « Augmented Grammars »"),
    ("3.3", "3.3", "reformulation : « Searching for Solutions » devient "
                   "« Search Algorithms »"),
    ("24.4", "25.6", "renommage : « Reconstructing the 3D World » devient "
                    "« The 3D World » au ch. 25"),
    ("24.6", "25.7", "renommage : « Using Vision » devient « Using Computer Vision » "
                    "au ch. 25"),
    ("25.1", "26.1", "renommage : « Introduction » (robotique) devient « Robots » "
                    "au ch. 26"),
    ("25.4", "26.5", "renommage : « Planning to Move » devient « Planning and "
                    "Control » au ch. 26"),
    ("26.1", "27.1", "renommage : « Weak AI: Can Machines Act Intelligently? » "
                    "devient « The Limits of AI »"),
    ("26.2", "27.2", "renommage : « Strong AI: Can Machines Really Think? » devient "
                    "« Can Machines Really Think? »"),
    ("26.3", "27.3", "renommage : « The Ethics and Risks of Developing Artificial "
                    "Intelligence » devient « The Ethics of AI »"),
    ("27.1", "28.1", "renommage : « Agent Components » devient « AI Components »"),
    ("27.2", "28.2", "renommage : « Agent Architectures » devient « AI "
                    "Architectures »"),
]

CORRESPONDANCE_CHAPITRES_DECLAREE: list[tuple[str, list[str], str]] = [
    # (numero 4e, numeros 3e, motif) — correspondance declaree entre chapitres.
    # Elle prime sur l'appariement automatique (qui ne compte que les sections de
    # meme titre) quand l'edition a fusionne, scinde ou renomme des chapitres.
    ("10", ["12"], "la 4e porte la representation des connaissances au ch. 10, la 3e "
                   "au ch. 12 : decalage de deux chapitres"),
    ("11", ["10", "11"], "la 4e fusionne en un seul ch. 11 les ch. 10 (« Classical "
                        "Planning ») et 11 (« Planning and Acting in the Real World ») "
                        "de la 3e"),
    ("15", [], "« Probabilistic Programming » n'existe pas dans la 3e : chapitre propre "
               "a la 4e"),
    ("18", ["17"], "la 4e fait du multiagent un chapitre a part entiere ; la 3e "
                   "l'aborde dans les sections 17.5 et 17.6 de « Making Complex "
                   "Decisions »"),
    ("17", ["17"], "la 4e scinde le ch. 17 de la 3e : la partie multiagent part au "
                   "ch. 18, la partie decisionnelle reste au ch. 17"),
    ("19", ["18"], "la 4e supprime le ch. 19 de la 3e (« Knowledge in Learning » : "
                   "apprentissage par explication, information de pertinence, "
                   "programmation inductive) et confirme le ch. 18 comme "
                   "« Learning from Examples »"),
    ("21", [], "« Deep Learning » n'existe pas dans la 3e : chapitre propre a la 4e"),
    ("23", ["22", "23"], "la 4e fusionne en un seul ch. 23 les ch. 22 (« Natural "
                        "Language Processing ») et 23 (« Natural Language for "
                        "Communication ») de la 3e"),
    ("24", [], "« Deep Learning for Natural Language Processing » n'existe pas dans "
               "la 3e : chapitre propre a la 4e"),
    ("25", ["24"], "la 4e renomme « Perception » en « Computer Vision »"),
    ("26", ["25"], "memes sections, la robotique passe du ch. 25 au ch. 26"),
    ("27", ["26"], "la 4e renomme « Philosophical Foundations » en « Philosophy, "
                   "Ethics, and Safety of AI »"),
    ("28", ["27"], "la 4e renomme « AI: The Present and Future » en « The Future "
                   "of AI »"),
]

def _title_score(a: str, b: str) -> float:
    """Similarite entre deux titres de section : max(ratio de sequence, jaccard de jetons).

    Le jaccard de jetons rattrape les formulations qui different d'un mot
    (« Local Search Algorithms and Optimization Problems » contre « Local Search and
    Optimization Problems ») ; le ratio de sequence rattrape les variantes
    orthographiques.
    """
    norm_a, norm_b = _norm(a), _norm(b)
    if not norm_a or not norm_b:
        return 0.0
    ratio = difflib.SequenceMatcher(None, norm_a, norm_b).ratio()
    set_a, set_b = set(_tokens(a)), set(_tokens(b))
    if not set_a or not set_b:
        return ratio
    jaccard = len(set_a & set_b) / len(set_a | set_b)
    return max(ratio, jaccard)

def _appariement_flou_possible(titre_a: str, titre_b: str) -> bool:
    """Le rapprochement flou exige deux jetons significatifs communs.

    Un seul mot commun ne prouve rien : « Applications » et « Generalization » ne
    se ressemblent que par leur faible longueur. Deux jetons communs, eux, sont un
    signal de reformulation. Les titres generiques sont exclus du rapprochement flou
    : ils ne designent aucune section en particulier.
    """
    if _norm(titre_a) in TITRES_GENERIQUES or _norm(titre_b) in TITRES_GENERIQUES:
        return False
    set_a, set_b = set(_tokens(titre_a)), set(_tokens(titre_b))
    return len(set_a & set_b) >= 2

def match_sections(sections_3e: list[dict], sections_4e: list[dict],
                   seuil: float = 0.75) -> list[dict]:
    """Apparie les sections des deux editions, titre a titre.

    Trois passes, dans cet ordre :
    1. **identite de titre** — les deux titres normalises sont egaux ;
    2. **renommage declare** — la table `RENOMMAGES_DECLARES` ;
    3. **reformulation** — similarite au-dessus du seuil, avec deux jetons
       significatifs communs.

    L'appariement est injectif : une section ne peut servir qu'une fois. Ce qui
    reste sans pendant est un ecart declare, jamais un rapprochement invente.
    """
    par_numero_3e = {row["number"]: row for row in sections_3e}
    par_numero_4e = {row["number"]: row for row in sections_4e}

    appaires: dict[int, list[tuple[int, float, str]]] = {}
    pris_3e: set[int] = set()

    # passe 1 — identite de titre
    index_3e: dict[str, list[int]] = {}
    for j, row_3e in enumerate(sections_3e):
        index_3e.setdefault(_norm(row_3e["title"]), []).append(j)
    for i, row_4e in enumerate(sections_4e):
        for j in index_3e.get(_norm(row_4e["title"]), []):
            if j not in pris_3e:
                appaires[i] = [(j, 1.0, "commun")]
                pris_3e.add(j)
                break

    # passe 2 — renommages declares (une section 4e peut regrouper plusieurs
    # sections 3e : c'est un regroupement d'edition, pas un appariement un-a-un)
    declares: list[tuple[int, int]] = []
    for numero_3e, numero_4e, motif in RENOMMAGES_DECLARES:
        row_4e = par_numero_4e.get(numero_4e)
        row_3e = par_numero_3e.get(numero_3e)
        if row_4e is None or row_3e is None:
            continue
        i = sections_4e.index(row_4e)
        j = sections_3e.index(row_3e)
        if j in pris_3e:
            continue
        declares.append((i, j))
        pris_3e.add(j)
    par_section_4e: dict[int, int] = {}
    for i, _ in declares:
        par_section_4e[i] = par_section_4e.get(i, 0) + 1
    for i, j in declares:
        statut = "regroupe" if par_section_4e[i] > 1 else "renomme"
        appaires.setdefault(i, []).append((j, 1.0, statut))

    # passe 3 — reformulation
    candidates: list[tuple[float, int, int]] = []
    for i, row_4e in enumerate(sections_4e):
        if i in appaires:
            continue
        for j, row_3e in enumerate(sections_3e):
            if j in pris_3e:
                continue
            if not _appariement_flou_possible(row_4e["title"], row_3e["title"]):
                continue
            score = _title_score(row_4e["title"], row_3e["title"])
            if score >= seuil:
                candidates.append((score, i, j))
    candidates.sort(reverse=True)
    for score, i, j in candidates:
        if i in appaires or j in pris_3e:
            continue
        appaires[i] = [(j, score, "commun")]
        pris_3e.add(j)

    rows = []
    for i, row_4e in enumerate(sections_4e):
        matchs = appaires.get(i)
        if not matchs:
            rows.append({
                "titre_4e": row_4e["title"],
                "section_4e": row_4e["number"],
                "chapitre_4e": _chapter_of(row_4e),
                "titre_3e": "",
                "section_3e": "",
                "chapitre_3e": "",
                "similarite": "",
                "statut": "absent_de_la_3e",
            })
            continue
        for j, score, statut in matchs:
            twin = sections_3e[j]
            rows.append({
                "titre_4e": row_4e["title"],
                "section_4e": row_4e["number"],
                "chapitre_4e": _chapter_of(row_4e),
                "titre_3e": twin["title"],
                "section_3e": twin["number"],
                "chapitre_3e": _chapter_of(twin),
                "similarite": f"{score:.2f}" if statut == "commun" else "declare",
                "statut": statut,
            })
    return rows

def build_coverage(edition: str, toc: list[dict], phases: list[Phase],
                   comps: dict[int, dict], chapter_map: dict[str, dict],
                   cite_to_phase_4e: dict[str, list[Phase]]) -> list[dict]:
    """(section, phase, carnets, competences, couvert) pour une edition donnee.

    Les references de chapitre du parcours sont ecrites dans la numerotation de la 4e
    (verifie : ch. 23-24 = NLP 4e). Pour la 3e, la correspondance se fait par le
    chapitre apparie (`chapter_map`), jamais par identite de numero.
    """
    cite_to_phase: dict[str, list[Phase]] = {}
    for chapter, phases_4e in cite_to_phase_4e.items():
        if edition == "4e":
            cite_to_phase.setdefault(chapter, []).extend(phases_4e)
        else:
            for twin in chapter_map.get(chapter, {}).get("chapitres_3e", []):
                cite_to_phase.setdefault(twin, []).extend(phases_4e)

    rows = []
    for row in toc:
        if row["kind"] not in ("section", "chapter"):
            continue
        chapter = _chapter_of(row) if row["kind"] == "section" else row["number"]
        phases_citing = cite_to_phase.get(chapter, [])
        notebooks, competences, labels = [], [], []
        for phase in phases_citing:
            labels.append(phase.label)
            for step in phase.steps:
                notebooks.extend(step.notebooks)
                info = comps.get(step.number)
                if info:
                    competences.extend(info["competences"])
        rows.append({
            "edition": edition,
            "niveau": row["kind"],
            "numero": row["number"],
            "titre": row["title"],
            "chapitre": chapter,
            "page_pdf": row["pdf_page"],
            "phases": "; ".join(labels),
            "carnets": "; ".join(dict.fromkeys(notebooks)),
            "competences": "; ".join(dict.fromkeys(competences)),
            "couvert": "oui" if labels else "non",
        })
    return rows
