#!/usr/bin/env python3
"""Couche d'ANALYSE de la perte de plan (#26364, tranche T7).

`scripts/notebook_tools/detect_notebook_plan_loss.py` (l'organe) lit les
carnets, interroge git, parse les options et rend un code de sortie. Ce
module ne fait rien de tout cela : il reçoit du texte ou des structures
DÉJÀ lues et rend des structures. Aucune lecture de fichier, aucune
écriture, aucun appel réseau, aucune lecture de l'horloge, aucune
journalisation, aucun `print`, aucun code de sortie.

Ce que ce module décide
-----------------------
* la NORMALISATION d'un titre de plan (`_normalize_heading`) et celle du
  texte du head (`_normalize_for_search`) ;
* les TOKENS significatifs d'un titre (`_significant_tokens`) ;
* l'EXTRACTION des titres (`extract_headings`), du texte markdown
  (`_load_notebook_text`) et des blocs en gras inline
  (`_extract_bold_inline`) ;
* le PRÉDICAT de substance en trois passes
  (`_substance_present_heuristic`) ;
* la JUSTIFICATION par le body de la PR (`_parse_pr_body_markers`,
  `_apply_body_justifications`) et le VERDICT bloquant
  (`_blocking_findings`).

Ce qui reste dans l'organe
--------------------------
Les effets : lecture des carnets sur le disque ou via `git show`, lecture
du fichier de body, résolution des refs, journalisation, écriture de la
sortie et code de sortie. La flèche est à sens unique : l'organe importe ce
module, ce module n'importe jamais l'organe. Les noms extraits restent
accessibles dans l'espace de noms de l'organe (import explicite) : rien ne
change pour les scripts et les tests qui l'importent.
"""
from __future__ import annotations

import re
import unicodedata
from typing import Protocol


class CheminNotebook(Protocol):
    """Ce que l'organe passe comme chemin de carnet : un objet `Path`.

    Le module ne lit aucun fichier : il ne demande au chemin que son NOM
    (`name`), celui que porte le marker `plan-loss:` du body de la PR.
    """

    @property
    def name(self) -> str: ...


# Tokens consideres comme du bruit dans la normalisation d'un titre de plan
# (numerals de section `1.`, `2.3.1`, etc. + ponctuation terminale). Un titre
# `### 1. Installation et imports` et `### Installation et imports` normalisent
# identiquement -- sinon une simple renumerotation de la PR (genre 1.x vers 1.y
# pour inserer une nouvelle section) fausserait 100 % du diff.
_NUMERAL_PREFIX_RE = re.compile(r"^\s*\d+(?:\.\d+)*\.?\s+")
_TRAILING_PUNCT_RE = re.compile(r"[^\w\s]+$", re.UNICODE)


# Patterns de substance a chercher dans le head, avec leur level de robustesse.
# Ordre du plus strict au plus souple :
#   1. Titre exact (apres normalisation) -- rare en pratique mais propre.
#   2. Titre en gras inline `**Mon titre**` (retrogradation legitime).
#   3. Au moins un token significatif dans le head, en prose bold (`**Mon ...**`)
#      -- capte une absorption dans une section renommee.
#
# Les recherches sont faites sur le head NORMALISE (memes transformations que
# pour les titres) pour absorber les variations de casse et d'accents dans
# le texte du head.

# Capture le contenu d'un bloc bold inline, et OPTIONNELLEMENT le complement
# textuel immediat (jusqu'au prochain `**`, fin de paragraphe ou point final).
# Le cas fondateur est `**Prerequis** : SW-3 Graph Operations.` -- la substance
# complete (`prerequis : sw-3 graph operations`) sert d'ancre pour la passe 2
# du predicat anti-FP, alors que le strict titre `prerequis` raterait
# l'enrichissement que l'auteur a mis dans la phrase. Le sous-groupe optionnel
# 2 capte la queue ` : SW-3 Graph Operations` quand elle existe, et le sous-
# groupe 1 seul rend la substance deja vue avant.
# Lookahead `(?=\n|\*\*|\Z)` : la queue ne franchit jamais un retour ligne
# (classe niee `[^\n]`), donc s'arreter sur TOUT `\n` -- pas seulement `\n\n`
# -- ne change aucune queue existante ; cela capture en plus les blocs bold
# en fin de ligne suivis d'un contenu non vide (forme « label : » + liste
# numerotee colle, ex. `**Instructions**:\n1. ...`), invisibles avec `\n\n`
# (#20777 : le re-rendu EN retrogradait `### Instructions` en label bold
# suivi de sa liste, la passe 2 ne voyait plus la substance -> LOST_SECTION).
_BOLD_INLINE_RE = re.compile(
    r"\*\*([^*\n]+?)\*\*([^\n]*?)(?=\n|\*\*|\Z)",
    re.DOTALL,
)
_HEADING_LINE_RE = re.compile(r"^[ \t]*(#{1,6})\s+(.+?)\s*$", re.MULTILINE)


def _normalize_heading(text: str) -> str:
    """Normalise un titre de plan pour la comparaison ENSEMBLE.

    Etapes (dans l'ordre, chacune fondee sur une mesure reelle du ticket) :

    1. ``unicodedata.normalize('NFKD', text)`` decompose les caracteres
       composes (`Prerequis` -> `Prerèquis`) ; retire les marques
       diacritiques (`̀..ͯ`). Sans cette passe, 10 titres de
       #14117 sont declares disparus alors qu'ils sont re-accentues.
    2. Lowercase (insensible a `Objectifs` vs `OBJECTIFS`).
    3. Retire le prefixe numeral de section `1.`, `2.3.1`, `1.2 ` -- sinon
       une renumerotation honnete (deplacee par l'auteur pour inserer une
       section) fausse l'ensemble des titres de 100 %.
    4. Retire la ponctuation terminale (un titre `Quand utiliser X ?` et
       `Quand utiliser X` sont le meme plan).
    5. Collapse les espaces blancs.

    La normalisation est UNIQUEMENT pour la comparaison ; les titres
    remontes dans les findings sont la forme ORIGINALLE (cf. ``base_heading``
    dans le finding), pour que le reviewer pointe immediatement la section
    dans le body de la PR.
    """
    if not text:
        return ""
    nfkd = unicodedata.normalize("NFKD", text)
    ascii_form = "".join(c for c in nfkd if not unicodedata.combining(c))
    lower = ascii_form.lower()
    no_numeral = _NUMERAL_PREFIX_RE.sub("", lower)
    no_punct = _TRAILING_PUNCT_RE.sub("", no_punct := no_numeral)
    collapsed = re.sub(r"\s+", " ", no_punct).strip()
    return collapsed

def _significant_tokens(text: str) -> set[str]:
    """Tokens significatifs d'un titre pour la passe 3 (recherche fuzzy).

    Le contrat IDEMPOTENT : la fonction normalise en interne (NFKD + strip
    combining + lowercase + collapse whitespace) AVANT de tokenizer, de sorte
    qu'un caller peut lui passer un titre brut (accents, casse variables)
    sans avoir a appeller ``_normalize_heading`` au prealable. Cette API est
    plus sure que la stricte entree-normalisee : un oubli de normalisation
    cote appelant ne change pas le verdict.

    Un titre `Objectifs d'apprentissage` rend {'objectifs', 'apprentissage'}
    apres strip accents. Un titre `Prérequis opérationnels` rend le meme
    ensemble que sa version ASCII-isee -- sinon une recherche de substance
    sur un titre accentue a la base aurait un comportement non-intuitif.
    Tokens < 4 caracteres exclus (le bruit `de` / `la` / `les` ferait
    apparaitre de la substance dans le head partout). Un titre vide rend
    l'ensemble vide et la passe 3 ne le retrouvera jamais -- c'est
    exactement le comportement desire (un titre vide ne porte pas de
    substance identifiable).
    """
    if not text:
        return set()
    normalized = _normalize_heading(text)
    if not normalized:
        return set()
    return {tok for tok in re.split(r"\s+", normalized) if len(tok) >= 4}

def extract_headings(nb: dict) -> list[tuple[int, str, str]]:
    """Retourne ``[(cell_idx, level, heading_text)]`` pour les cellules markdown.

    ``level`` est le numero de `#` (1..6) du titre -- memorise pour permettre
    une passe de robustesse future (la perte d'un H2 est plus grave que celle
    d'un H5), mais cette discrimination n'est pas exploitee dans le predicat
    actuel : un titre absent du plan reste un titre absent, quel que soit
    son niveau.

    Le SOURCE d'une cellule est generalement une liste de lignes en nbformat ;
    on joint avec saut de ligne pour permettre la detection multi-ligne.
    """
    out: list[tuple[int, str, str]] = []
    for idx, c in enumerate(nb.get("cells", [])):
        if c.get("cell_type") != "markdown":
            continue
        src = c.get("source", [])
        src = "\n".join(src) if isinstance(src, list) else (src or "")
        for m in _HEADING_LINE_RE.finditer(src):
            level = len(m.group(1))
            text = m.group(2).strip()
            if text:
                out.append((idx, level, text))
    return out

def _load_notebook_text(nb: dict) -> str:
    """Texte markdown complet d'un notebook pour la recherche de substance.

    Utilise pour la passe 3 (token-significatif-survit-dans-le-head). Le
    contenu des cellules markdown est joint avec double saut de ligne pour
    eviter qu'une fin de cellule colle avec un debut de cellule suivante
    cree une fausse continuite de phrase.
    """
    parts: list[str] = []
    for c in nb.get("cells", []):
        if c.get("cell_type") != "markdown":
            continue
        src = c.get("source", [])
        src = "\n".join(src) if isinstance(src, list) else (src or "")
        if src.strip():
            parts.append(src)
    return "\n\n".join(parts)

def _substance_present_heuristic(
    base_heading_norm: str,
    head_headings_norm: set[str],
    head_bold_norm: set[str],
    head_text_norm: str,
) -> tuple[bool, str | None]:
    """Cherche la substance d'un titre absent dans le head.

    Trois passes, du plus strict au plus souple :

    1. **Titre exact** : le titre normalise est-il parmi les titres du head ?
       Si oui, `SUBSTANCE_FOUND_RENAMED_SECTION` -- c'est une migration
       minimale (rare en pratique, mais la passe la plus sure).
    2. **Inline bold** : le titre normalise est-il le contenu d'un bloc
       `**...**` du head ? Si oui, `SUBSTANCE_FOUND_INLINE_BOLD` --
       retrogradation legitime (titre H2 -> paragraphe bold `#3966` ou
       transformation analogue).
    3. **Token significatif** : au moins un token significatif du titre survit-il
       dans le head ? Si oui, `SUBSTANCE_FOUND_TOKEN_MATCH` -- c'est le cas
       d'absorption dans une section renommee (le titre `### Quand utiliser
       quel endpoint ?` disparait, mais `endpoint` survit dans le tableau de
       comparaison `### Interpretation : DBpedia vs Wikidata`).

    Retourne ``(found, mode)``. ``found == True`` : ne PAS emettre de
    ``LOST_SECTION`` (le predicat conclut que la substance a ete preservee
    ailleurs). ``found == False`` : emettre le finding de perte.

    Les ``mode`` de retour (``None`` quand absent) sont des chaines courtes
    stables -- utiles en sortie machine pour discriminer les strategies du
    garde par poste de verite.
    """
    if base_heading_norm in head_headings_norm:
        return True, "SUBSTANCE_FOUND_RENAMED_SECTION"
    # Passe 2 -- retrogradation `### X` -> `**X** : complement`. Le titre
    # normalise peut etre un PREFIXE d'un bold inline normalise (qui inclut
    # le complement ` : SW-3 Graph Operations`). On accepte le membership
    # direct OU prefixe (espace-separe) pour absorber les deux formes :
    # `**Prerequis**` seul et `**Prerequis** : SW-3 Graph Operations`.
    for hb in head_bold_norm:
        if hb == base_heading_norm or hb.startswith(base_heading_norm + " "):
            return True, "SUBSTANCE_FOUND_INLINE_BOLD"
    base_tokens = _significant_tokens(base_heading_norm)
    if base_tokens:
        # Au moins UN token significatif survit-il dans le head normalise ?
        head_token_set = set(re.split(r"\s+", head_text_norm))
        surviving = base_tokens & head_token_set
        if surviving:
            return True, "SUBSTANCE_FOUND_TOKEN_MATCH"
    return False, None

def _normalize_for_search(text: str) -> str:
    """Normalisation pour la recherche de substance dans le head du PR.

    Meme politique que ``_normalize_heading`` : NFKD + strip diacritiques +
    lowercase + collapse espaces + strip ponctuation terminale. Applique au
    TEXTE du head (cellules entieres, blocs bold inline, paragraphes
    complets) pour que la passe 2 (bold inline) et la passe 3 (token
    significatif) absorbent les variations de casse/accents **et** de
    ponctuation terminale (un bloc `**Prerequis** : SW-3 Graph Operations.`
    doit matcher `prerequis : sw-3 graph operations`, sans le point final).

    La ponctuation INTERNE est preservee (utile pour les bold inline :
    `**Objectifs d'apprentissage**` doit etre trouvable comme
    `objectifs d'apprentissage` apres normalisation).
    """
    if not text:
        return ""
    nfkd = unicodedata.normalize("NFKD", text)
    ascii_form = "".join(c for c in nfkd if not unicodedata.combining(c))
    lower = ascii_form.lower()
    no_terminal_punct = _TRAILING_PUNCT_RE.sub("", lower)
    return re.sub(r"\s+", " ", no_terminal_punct).strip()

def _extract_bold_inline(nb: dict) -> set[str]:
    """Blocs ``**Foo**`` du head (formes normalisees).

    Une retrogradation legitime `### Prerequis` -> `**Prerequis** : SW-3
    Graph Operations` retire le titre du plan mais laisse le bloc bold
    intact. La passe 2 de ``_substance_present_heuristic`` retrouve ce cas.
    """
    out: set[str] = set()
    full = _load_notebook_text(nb)
    for m in _BOLD_INLINE_RE.finditer(full):
        body = m.group(1).strip()
        tail = (m.group(2) or "").strip() if m.lastindex and m.lastindex >= 2 else ""
        # 1. La queue complete (`Prerequis : SW-3 Graph Operations`) -- plus
        #    discriminante que le strict titre bold.
        full_phrase = (body + (" " + tail if tail else "")).strip()
        if full_phrase:
            out.add(_normalize_for_search(full_phrase))
        # 2. Le titre bold isole (fallback si la queue est vide).
        if body:
            out.add(_normalize_for_search(body))
    return out

def _parse_pr_body_markers(pr_body: str, notebook_path: CheminNotebook) -> set[str]:
    """Parse les markers ``plan-loss: section assumee -- <nb> section: <titre> : <raison>``.

    Le titre est matche apres NORMALISATION (le body PR est ecrit par un humain,
    avec accents et casse variables ; on normalise pour absorber). La clef de
    justification est la forme normalisee du titre (``base_heading_normalized``
    dans le finding). Cf. `_parse_pr_body_markers` de
    ``detect_md_content_loss.py`` pour la meme politique par-cellule (#13491).

    Un marker est valide si TOUT est present : mot-cle ``plan-loss``, token
    ``section assumee``, chemin ou basename du notebook, token ``section:
    <titre>`` (le titre est tout ce qui suit ``section:`` jusqu'au `` :``
    final), et une raison non vide. Un marker malforme est inerte (ne leve
    AUCUNE suppression sur aucun finding -- comportement preserve).
    """
    if not pr_body:
        return set()
    NB_TAIL_RE = r"[^\s:]+"
    # Le titre peut contenir un sous-detail numerique separe par des `:` (ex.
    # `Duree estimee : 45 minutes`) -- le `(.+?)` non-greedy de la version
    # precedente capturait uniquement `Duree estimee` (jusqu'au PREMIER `:`)
    # et le titre normalise ne matchait jamais le `base_heading_normalized`
    # `duree estimee : 45 minutes` du finding. Le passage en `(.+)` greedy +
    # `\s+:\s+\S.*?$` force le backtrack a consommer le titre COMPLET (y
    # compris les `:` internes) et n'isole la raison qu'au DERNIER `\s+:\s+`
    # de la ligne. Cf. PR #16218 cycle c.615.
    PAT = re.compile(
        r"^plan-loss\s*:\s*section\s+assum[eé]+(?:e|ée)\s*(?:--|—)\s*"
        r"(?P<nb>" + NB_TAIL_RE + r")"
        r"\s+section\s*:\s*(?P<title>.+)"
        r"\s+:\s+(?P<reason>\S.*?)$",
        re.MULTILINE,
    )
    nb_name = notebook_path.name
    justified: set[str] = set()
    for m in PAT.finditer(pr_body):
        nb_token = m.group("nb").rstrip("/").rstrip(":")
        if nb_token != nb_name and not nb_token.endswith("/" + nb_name):
            continue
        title_raw = m.group("title").strip()
        if not title_raw:
            continue
        justified.add(_normalize_heading(title_raw))
    return justified

def _apply_body_justifications(findings: list[dict], justified_norm_titles: set[str]) -> list[dict]:
    """Supprime les findings ``LOST_SECTION`` justifies par le body, en gardant une trace.

    Trace preservee (cf. ``_apply_body_justifications`` de
    ``detect_md_content_loss.py`` -- meme politique) : un finding
    ``LOST_SECTION`` sur un titre normalise justifie est remplace par un
    finding de meme cle mais de kind ``LOST_SECTION_JUSTIFIED_BY_BODY``. La
    sortie n'est pas masquee : un auditeur en review voit ce qui s'est
    passe ; seul le verdict binaire du ``--check`` le rend vert.
    """
    if not justified_norm_titles:
        return findings
    out: list[dict] = []
    for f in findings:
        if (
            f.get("kind") == "LOST_SECTION"
            and f.get("base_heading_normalized") in justified_norm_titles
        ):
            f2 = dict(f)
            f2["kind"] = "LOST_SECTION_JUSTIFIED_BY_BODY"
            out.append(f2)
        else:
            out.append(f)
    return out

def _blocking_findings(findings: list[dict]) -> list[dict]:
    """Findings qui font rougir ``--check`` : ``LOST_SECTION`` non justifiees.

    ``SUBSTANCE_FOUND`` (perte apparente, substance retrouvee ailleurs) et
    ``STRUCTURE_DRIFT`` (signal informatif de compte de cellules -- la
    detection de perte tourne malgre lui, cf. scan_notebook) ne bloquent
    pas, pas plus que les ``LOST_SECTION_JUSTIFIED_BY_BODY``.
    """
    return [f for f in findings
            if not str(f.get("kind", "")).endswith("JUSTIFIED_BY_BODY")
            and f.get("kind") not in ("SUBSTANCE_FOUND", "STRUCTURE_DRIFT")]
