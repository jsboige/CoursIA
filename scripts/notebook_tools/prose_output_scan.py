#!/usr/bin/env python3
"""Couche de LECTURE des carnets pour le ratchet prose<->sorties (#26364, T7).

Ce module est la partie PURE de l'organe
``scripts/notebook_tools/check_prose_output_numbers.py`` : il recoit un carnet
DEJA CHARGE et rend les nombres, les citations et les spans gouvernes. Il ne
fait aucun effet de bord -- ni reseau, ni disque, ni horloge, ni journal, ni
sous-processus. L'organe garde la lecture des fichiers, le rapport et les
effets (ratchet de base, balayage du stock, code de sortie).

Ce qui sort d'ici :
- ``extract_numbers`` : les nombres d'un texte (cote prose ET cote sorties) ;
- ``output_numbers`` : les nombres de toutes les sorties d'un carnet ;
- ``citation_matches`` : la correspondance numerique d'une citation avec le
  pool de sorties ;
- ``lecture_cells`` : les indices des cellules markdown de lecture ;
- ``_quoted_governed_spans`` : les spans des nombres gouvernes par un
  mot-cle bibliographique ;
- ``analyze_notebook`` : le resultat complet d'un carnet (citations verifiees
  et findings), avec ``Finding`` et ``NotebookResult`` comme modele de donnee.

Le contrat est stable : la semantique des exemptions (precision, backticks,
liens, DOI, arXiv, annees, valeurs declarees, derivees fractionnaires) et le
verdict de correspondance n'ont pas change d'un fichier a l'autre -- c'est
la coupe qui change, pas la regle. Un harnais d'equivalence rejoue les deux
cotes sur un jeu de scenarios et exige un ecart nul.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from decimal import Decimal, InvalidOperation, ROUND_DOWN, ROUND_HALF_EVEN


# --- Perimetre prose de lecture ---------------------------------------------

LECTURE_HEADING_RE = re.compile(
    r"^#{1,6}\s.*\b(Lecture|Interpr[eé]tation|Interpretation|Ce que|[AÀ] retenir|Bilan|Conclusion)\b",
    re.MULTILINE,
)

# --- Nombres -----------------------------------------------------------------
# Separateurs de milliers frances (espace, insecable, fine, fine insecable)
# neutralises entre deux chiffres avant tokenisation.
_THIN_SPACES = "    "

_NUM_RE = re.compile(r"[-−]?\d+(?:[.,]\d+)?")
_FRACTION_DERIVATION_RE = re.compile(
    r"\d+\s*/\s*\d+\s*=\s*([-−]?\d+(?:[.,]\d+)?)"
)
_BACKTICK_RE = re.compile(r"`[^`\n]*`")
# Identifiants, pas des mesures : numeros arXiv (2202.05822), DOI, dates --
# mesurés dans les liens markdown de la bibliographie (CLIPasso, census
# initial). Le texte du lien ET sa cible sont exemptes, plus les URLs nues.
_LINK_RE = re.compile(r"!?\[[^\]]*\]\([^)]*\)")
_URL_RE = re.compile(r"https?://\S+")
# DOI en texte nu (identifiant bibliographique, pas une mesure) : mesure sur
# QC-Py-08 cellule 71 -- l'extracteur y lisait 10.3905, 4.060, 10.1111,
# -6261.1952 et 10.1086 comme des valeurs, fragments des tokens
# « DOI 10.3905/jpm.2010.36.4.060 », « DOI 10.1111/j.1540-6261.1952.tb01525.x »,
# « DOI 10.1086/294846 » hors de tout lien. Le token ENTIER (prefixe 10.xxxx +
# suffixe) est exempt, comme une URL ; une mesure a 3+ decimales SANS slash
# apres le prefixe reste verifiee.
_DOI_RE = re.compile(r"\b10\.\d{4,9}/\S+")
# Identifiant arXiv NU (sans lien ni backticks) : « arXiv 2511.07312 »,
# « arXiv:1512.06808 », mesure du stock du 25/11 -- **156 des 863 findings**
# (18 %) lus comme des mesures n'en sont pas. Meme classe que le DOI : le
# token YYMM.NNNNN est un identifiant, pas une grandeur. La forme borne les
# deux premiers chiffres a l'annee d'un identifiant moderne (07 a 99) et le
# mois a 01-12, ce qui garde hors exemption une mesure comme « 1234.5678 »
# (mois 34 n'existe pas) ; un identifiant entier de 4 ou 5 chiffres apres le
# point est exempte comme le DOI.
_ARXIV_RE = re.compile(r"\b(?:0[7-9]|[1-9]\d)(?:0[1-9]|1[0-2])\.\d{4,5}\b")
# Valeur DECLAREE citee (litterature/theorie), pas mesuree : l'auteur dit lui-meme
# que le nombre n'est pas le sien (« la prediction 4,267 ... est citee », seuil
# 3-SAT de Complexity-02b/02c, mesure dans le census initial). L'exemption porte
# sur le nombre GOUVERNE par le mot-cle (fenetre _QUOTED_WINDOW), jamais sur la
# ligne entiere (sonde Hermes #27233, faux negatif 1 : « l'article rapporte
# 0.0742, notre run rend 0.0859 » ne doit exempter que 0.0742).
_QUOTED_VALUE_RE = re.compile(
    r"\b(cit[eé]e?s?|papier|article|litt[eé]rature|literature|"
    r"th[eé]or[eè]me|theorem|conjecture|pr[eé]diction|prediction)\b",
    re.IGNORECASE,
)
_QUOTED_WINDOW = 40
_MIN_DECIMALS = 3
_YEAR_MIN, YEAR_MAX = 1900, 2100

# Deux classes mesurees sur ICT-35 (PR #28523) restent SANS exemption, et c'est
# un choix, pas un trou :
#   (1) la mesure d'une version ANTERIEURE du meme carnet -- vraie, attestee au
#       ledger (docs/ledgers/11690-ict-consolidation.md), mais absente des
#       sorties commitees, donc invérifiable par le lecteur qui regarde le
#       carnet. Lui ouvrir une exemption par mot-cle (« version precedente »,
#       « ancien run ») blanchirait n'importe quelle valeur : le mot-cle est
#       ecrit par celui qui cite, il ne prouve rien. Voie appliquee : declarer
#       la valeur historique entre backticks avec sa taille de corpus.
#   (2) la largeur DERIVEE de deux bornes d'intervalle (0.810 = 0.588 - (-0.222),
#       0.554 = 0.385 - (-0.169)) : les bornes sont dans les sorties, la
#       difference nulle part. L'exempter demanderait d'accepter TOUTE
#       difference de deux nombres du pool -- ce qui viderait la garde sur les
#       carnets riches en valeurs. Voie appliquee : citer les deux bornes.
# Les fixtures 19 et 20 du self-test pinent ce verdict : un futur elargissement
# d'exemption fait rougir le pre-controle au lieu de passer en silence.


def _normalize_digits(text: str) -> str:
    """Espaces de milliers francaises (famille insecable) entre chiffres -> rien.

    L'espace ORDINAIRE n'est PAS neutralisee : « F1 0.217 » (ICT-35, mesure) doit
    rester deux tokens, pas fusionner en 10.217. Les vrais separateurs de milliers
    typographiques (insecable, fine, fine insecable) le sont.
    """
    out = []
    for i, ch in enumerate(text):
        if ch in _THIN_SPACES:
            prev_digit = i > 0 and text[i - 1].isdigit()
            nxt_digit = i + 1 < len(text) and text[i + 1].isdigit()
            if prev_digit and nxt_digit:
                continue
        if ch == "−":
            ch = "-"
        out.append(ch)
    return "".join(out)


@dataclass
class NumToken:
    value: Decimal
    decimals: int
    raw: str


def _decimals_of(raw: str) -> int:
    sep = "," if "," in raw else ("." if "." in raw else "")
    return len(raw.split(sep)[1]) if sep else 0


def _to_decimal(raw: str) -> Decimal | None:
    try:
        return Decimal(raw.replace(",", "."))
    except InvalidOperation:
        return None


def extract_numbers(text: str) -> list[NumToken]:
    """Tous les nombres decimaux du texte, normalises (cote prose ET cote sorties)."""
    tokens = []
    for m in _NUM_RE.finditer(_normalize_digits(text)):
        raw = m.group(0)
        val = _to_decimal(raw)
        if val is None:
            continue
        tokens.append(NumToken(value=val, decimals=_decimals_of(raw), raw=raw))
    return tokens


# --- Cote sorties commitees --------------------------------------------------


_HTML_TAG_RE = re.compile(r"<[^>]+>")
_HTML_ENTITY_RE = re.compile(r"&[a-zA-Z#0-9]+;")
# Blocs invisibles au lecteur : le contenu de <style>/<script> n'est jamais
# rendu comme valeur -- un nombre qui n'y vit QUE la ne peut pas ancrer une
# citation (reserve ai-01 sur la fournee 8 ML-04). Retires ENTIERS, contenu
# compris, avant le depouillement des balises.
_HTML_INVISIBLE_RE = re.compile(
    r"<(style|script)\b[^>]*>.*?</\1\s*>", re.IGNORECASE | re.DOTALL
)


def output_numbers(nb: dict) -> list[NumToken]:
    """Nombres de toutes les sorties (stream + text/plain + text/markdown + text/html) des cellules code.

    ``text/markdown`` est lu depuis #27231 fournée 5 : les carnets de la série
    App-* (Search) rendent leurs mesures via ``display(Markdown(...))``, dont le
    ``text/plain`` est l'objet-repr ``<IPython.core.display.Markdown object>``
    (aucun nombre). Sans ce mime, 25 citations ancrées du stock étaient
    rapportées findings (App-18 : 25/29). Précédents multipart : check_equivalence,
    regression_scan, scan_enrich_quality lisent déjà ce mime.

    ``text/html`` est lu depuis la fournée 8 (ML-04) : les tables riches .NET
    Interactive portent leurs valeurs dans le texte des balises
    (``<pre>1.3080</pre>``), pas dans le ``text/plain`` -- les balises sont
    dépouillées avant extraction.
    """
    pool: list[NumToken] = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "code":
            continue
        for out in cell.get("outputs", []) or []:
            chunks: list[str] = []
            text = out.get("text")
            if isinstance(text, str):
                chunks.append(text)
            elif isinstance(text, list):
                chunks.extend(t for t in text if isinstance(t, str))
            data = out.get("data") or {}
            for mime in ("text/plain", "text/markdown"):
                payload = data.get(mime)
                if isinstance(payload, str):
                    chunks.append(payload)
                elif isinstance(payload, list):
                    chunks.extend(t for t in payload if isinstance(t, str))
            html = data.get("text/html")
            if isinstance(html, str):
                html_chunks = [html]
            elif isinstance(html, list):
                html_chunks = [t for t in html if isinstance(t, str)]
            else:
                html_chunks = []
            for chunk in html_chunks:
                # Tables riches .NET Interactive : les valeurs vivent dans le
                # texte des balises (<pre>1.3080861318665928</pre>), pas dans
                # le balisage -- on lit le texte hors balises. Les blocs
                # <style>/<script> sont retires avec leur contenu : leur
                # texte n'est pas rendu au lecteur (nombres invisibles).
                visible = _HTML_INVISIBLE_RE.sub(" ", chunk)
                text_only = _HTML_ENTITY_RE.sub(" ", _HTML_TAG_RE.sub(" ", visible))
                pool.extend(extract_numbers(text_only))
            for chunk in chunks:
                pool.extend(extract_numbers(chunk))
    return pool


# --- Correspondance numerique ------------------------------------------------


def _quantized(val: Decimal, prec: int, rounding: str) -> Decimal:
    return val.quantize(Decimal(1).scaleb(-prec), rounding=rounding)


def citation_matches(cit: NumToken, pool: list[NumToken], *, magnitude: bool = False) -> bool:
    """Egalite exacte, ou arrondi/troncature d'une sortie PLUS PRECISE.

    « 0.0859 » correspond a une sortie 0.0859375 (print formate), « 1,000 » a
    1.0000. Le sens inverse (citation plus precise que le print, p.ex. 1.99923
    vs 1.9992, Complexity-03e) est REFUSE : mesure sur le cas fondateur, la
    correspondance par extension de prefixe MASQUE le defaut -- la citation
    perimee 0.1953 matchait par prefixe une sortie 0.195 d'une AUTRE quantite.
    Ce residu reste un bruit du sweep report-only, jamais un masquage.

    ``magnitude=True`` (prose « ±0.002 ») : la citation est une AMPLITUDE, la
    sortie porte souvent la valeur SIGNEE (« +-0.002 pres », extrait -0.002) --
    la correspondance se joue alors sur |x| (2.11-Regularisation, 4 faux
    positifs du sweep #27233 : la sortie committee dit elle-meme « suit LASSO
    a +-0.002 pres »). Egalite de magnitude EXACTE, jamais floue.
    """
    for out in pool:
        candidates = (out.value, -out.value) if magnitude else (out.value,)
        for v in candidates:
            if v == cit.value:
                return True
            if out.decimals > cit.decimals:
                for rounding in (ROUND_HALF_EVEN, ROUND_DOWN):
                    try:
                        if _quantized(v, cit.decimals, rounding) == cit.value:
                            return True
                    except InvalidOperation:
                        continue
    return False


# --- Cote prose ---------------------------------------------------------------


@dataclass
class Finding:
    file: str
    cell_index: int
    line_no: int
    value: str
    line: str
    nearest: str | None = None


@dataclass
class NotebookResult:
    file: str
    citations_checked: int = 0
    findings: list[Finding] = field(default_factory=list)


def _nearest(cit: Decimal, pool: list[NumToken]) -> str | None:
    """Valeur de sortie la plus proche, pour le rapport (diagnostic, pas preuve)."""
    best = None
    best_gap = None
    for out in pool:
        gap = abs(out.value - cit)
        if best_gap is None or gap < best_gap:
            best, best_gap = out, gap
    return str(best.value) if best is not None else None


def lecture_cells(nb: dict) -> set[int]:
    """Indices des cellules markdown de lecture (entete marque + continuation)."""
    in_scope: set[int] = set()
    prev_in_scope = False
    for i, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "markdown":
            prev_in_scope = False
            continue
        src = "".join(cell.get("source", []))
        has_heading = bool(re.match(r"\s*#{1,6}\s", src))
        if LECTURE_HEADING_RE.search(src):
            in_scope.add(i)
            prev_in_scope = True
        elif prev_in_scope and not has_heading:
            # Prose de continuation du bloc de lecture (pas une nouvelle section).
            in_scope.add(i)
            prev_in_scope = True
        else:
            prev_in_scope = False
    return in_scope


def _quoted_governed_spans(line_norm: str) -> list[tuple[int, int]]:
    """Spans des nombres GOUVERNES par un mot-cle bibliographique.

    Premier nombre apres le mot-cle, dernier nombre avant, dans une fenetre
    bornee et sans nombre intermediaire : « l'article rapporte 0.0742, notre
    run rend 0.0859 » n'exempte que 0.0742 — les mesures du run restent
    verifiees (sonde Hermes #27233, faux negatif 1 ; l'ancien `search(line)`
    exemptait la ligne entiere et rendait le defaut fondateur invisible).
    """
    spans: list[tuple[int, int]] = []
    nums = list(_NUM_RE.finditer(line_norm))
    for kw in _QUOTED_VALUE_RE.finditer(line_norm):
        for n in nums:
            if n.start() >= kw.end() and n.start() - kw.end() <= _QUOTED_WINDOW:
                spans.append(n.span())
                break
        for n in reversed(nums):
            if n.end() <= kw.start() and kw.start() - n.end() <= _QUOTED_WINDOW:
                spans.append(n.span())
                break
    return spans


def analyze_notebook(nb: dict, rel_path: str) -> NotebookResult:
    result = NotebookResult(file=rel_path)
    pool = output_numbers(nb)
    for i in lecture_cells(nb):
        cell = nb["cells"][i]
        src = cell.get("source", [])
        # Exemptions calculees sur la cellule entiere, en coordonnees de la
        # MEME chaine normalisee que les positions cote nombres : calculer les
        # spans sur le texte brut faisait glisser les positions des nombres
        # (les separateurs de milliers NBSP sont retires cote nombres, pas cote
        # spans) et exempter a tort une mesure voisine d'un lien (sonde Hermes
        # #27233, faux negatif 2).
        cell_text = "".join(src)
        cell_norm = _normalize_digits(cell_text)
        exempt_spans = [m.span() for m in _BACKTICK_RE.finditer(cell_norm)]
        exempt_spans += [m.span() for m in _LINK_RE.finditer(cell_norm)]
        exempt_spans += [m.span() for m in _URL_RE.finditer(cell_norm)]
        exempt_spans += [m.span() for m in _DOI_RE.finditer(cell_norm)]
        exempt_spans += [m.span() for m in _ARXIV_RE.finditer(cell_norm)]
        derived_values = {
            _to_decimal(m.group(1))
            for m in _FRACTION_DERIVATION_RE.finditer(cell_text)
        }
        derived_values.discard(None)
        # Position de chaque ligne dans le texte concatene NORMALISE (les
        # spans sont en coordonnees de cell_norm, pas de la ligne brute).
        offset = 0
        for line_no, line in enumerate(src):
            line_norm = _normalize_digits(line)
            line_start, line_end = offset, offset + len(line_norm)
            offset = line_end
            # Exemption « valeur citee » bornee au nombre gouverne par le
            # mot-cle, pas a la ligne entiere (sonde Hermes #27233, FN 1).
            quoted_spans = _quoted_governed_spans(line_norm)
            for m in _NUM_RE.finditer(line_norm):
                raw = m.group(0)
                decimals = _decimals_of(raw)
                val = _to_decimal(raw)
                if val is None or decimals < _MIN_DECIMALS:
                    continue
                if _YEAR_MIN <= val <= YEAR_MAX and val == val.to_integral_value():
                    continue
                if val in derived_values:
                    continue
                abs_pos = line_start + m.start()
                if any(s <= abs_pos < e for s, e in exempt_spans):
                    continue
                if any(s <= m.start() < e for s, e in quoted_spans):
                    continue
                result.citations_checked += 1
                # « ±0.002 pres » : amplitude -- la sortie porte la valeur
                # signee, la correspondance se joue sur |x| (cf docstring).
                is_pm = line_norm[: m.start()].rstrip().endswith("±")
                if not citation_matches(
                    NumToken(val, decimals, raw), pool, magnitude=is_pm
                ):
                    result.findings.append(
                        Finding(
                            file=rel_path,
                            cell_index=i,
                            line_no=line_no,
                            value=raw,
                            line=line.strip(),
                            nearest=_nearest(val, pool),
                        )
                    )
    return result
