#!/usr/bin/env python3
"""Detect desaccented words in notebook markdown prose.

A "desaccented" word is an unaccented surface form whose accent-stripped twin
exists (accented) elsewhere in the *same* notebook -- the internal positive
control. E.g. `theoreme` is flagged (bucket `auto`) only if an accented
`théorème` was seen in that notebook. When no accented twin exists ANYWHERE --
the entirely-desaccented notebook of #17623, invisible to the twin control --
the word is still flagged (bucket `lexicon`) when its stripped form belongs to
the conservative cure dictionary of `detect_accent_stripping.py`.

This is the family seated by #14064: the user's coquille `individaux` was the
visible tip of a systematic markdown desaccentuation. The historical,
unhardened detector (the inline script in the issue) reported a raw
`37 286 occurrences` across `946/1219` notebooks -- but that count is a
*ceiling of candidates*, not a defect count. The three biggest hits
(`des` -> `des`, `sur` -> `sur`, `mesure` -> `mesure`) are legitimate
homographs / partitive articles / nouns that are genuinely different French
words, not typos, and together accounted for `6 084` (16%) of the ceiling.

Hardening therefore does NOT try to raise precision by scoring context (that
would overfit). It does five things, and validates by FALSE NEGATIVES (never
by hits):

1. **Exclusion lists.** A closed set of unaccented forms that are either (a)
   legitimate homographs of a distinct French word (`des`/`dès`, `sur`/`sûr`,
   `mesure`/`mesuré`, `cote`/`côté`, `tache`/`tâche`, `marche`/`marché`,
   `base`/`basé`, `type`/`typé`, ...), or (b) English technical cognats that
   legitimately survive unaccented in French prose (`inference`, `decision`,
   `precision`, `reference`, `regression`, `detection`, `generation`, `video`,
   `regime`, `complete`). These are reported in a separate "excluded" bucket,
   never as auto-flagged candidates.
2. **FR/EN prose gate.** A notebook whose markdown is English-dominant is not a
   French-desaccentuation candidate at all; it is skipped with `language=en`.
3. **Lexicon fallback (#17623, route 1).** The internal positive control is
   blind to a notebook whose prose is ENTIRELY desaccented: no accented twin
   exists anywhere, so the worst offender reported `0`. When a French notebook
   has no twin for a form, the detector now consults the conservative cure
   dictionary `ACCENT_PAIRS` of `detect_accent_stripping.py` (imported, never
   copied -- organ-first) and reports the hit in a distinct `lexicon` bucket.
   `ACCENT_PAIRS` only contains pairs whose stripped form is NOT a valid
   standalone French word, so the homograph classes that plagued the 96%-FP
   historical scan are excluded by construction; the local exclusion lists
   (homographs like `tache`/`tâche`, which the dictionary wrongly admits, and
   EN cognats) take precedence over the lexicon anyway.
4. **Hesitant participle/present forms (#16638).** `montre`, `donne`, `borne`...
   are the present tense or a noun; their accented twin (`montré`, `donné`,
   `borné`) is a past participle. The twin control used to auto-flag every
   occurrence: 13 forms, 13 146 `auto` occurrences on `main` at
   `7e774310047f0` (30/12/2026), 12.5% of the stock, and 79 once the rule
   below landed -- the rest were a legitimate present or a noun.
   The form stays a candidate only where the fault can exist: governed by an
   auxiliary (« il a montre », « est calcule »). Elsewhere it goes to the
   `homograph` bucket.
5. **Non-prose spans (#16638).** Link targets, bare URLs and HTML tags are
   masked before counting, on the `auto` side and on the twin side alike: a
   filename or an anchor is neither a fault nor a positive control. A link
   label and the `alt`/`title` text of a tag stay prose; a `<` that does not
   open a known HTML tag masks nothing.

Acceptance is by the forms it MUST catch, written as tests, never by its hit
count: `theoreme`, `etat`, `donnees`, `equilibre`, `entrainement` must be
flagged in a French notebook, and must NOT be flagged in an English one or when
the word is a homograph that only looks desaccented.

Usage: python detect_markdown_deaccent.py <notebook-or-dir> [more...] [--json]
                                   [--fail-on-findings]

Output: one line per notebook `COUNT TOTAL (AUTO auto / HOM homograph / COG
en-cognat / LEX lexicon), PATH`, then a machine-readable summary. A scan that
matches no notebook is an error (exit 1) -- a vacuous `0/0` is never a clean
scan (the scan_md_hierarchy.py lesson, #3968). `--fail-on-findings` exits 2
when any notebook has auto-flagged or lexicon candidates (advisory wiring
aggregates this rc to success, #17623 -- hardening it into a blocking gate is
the coordinator's call).
"""
import argparse
import json
import re
import sys
import unicodedata
from pathlib import Path

# Sibling import (organ-first, #17623 route 1): the lexicon is the conservative
# cure dictionary of detect_accent_stripping.py -- imported, never copied. If
# the two organs ever diverge on a pair, they diverge together.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from detect_accent_stripping import ACCENT_PAIRS  # noqa: E402

LEXICON_DEACCENTED = frozenset(ACCENT_PAIRS)

_WORD_RE = re.compile(r"[A-Za-zÀ-ÿ]{3,}")
# Inline code, fenced code blocks, and inline math. Desaccented words inside
# code/math are not prose defects; stripping them mirrors the issue's
# `re.sub(r"`[^`]*`", " ", text)` guard and extends it to fenced blocks.
_CODE_RE = re.compile(r"`[^`]*`|```.*?```|\$\$.*?\$\$|\$[^$]*\$", re.DOTALL)
# #16638 (mesure du 30/12) : les spans qui ne sont pas de la prose -- cible de
# lien, URL nue, balise HTML hors texte alternatif. Un nom de fichier ou une
# ancre porte la forme desaccentuee sans faute aucune. Le masque existait deja
# cote cure (`accents_canonical_cure._LINK_TARGET_RE`, `_BARE_URL_RE`,
# `_HTML_ATTR_RE`) ; le detecteur comptait ces spans. Meme doctrine que la cure
# pour une balise : son nom et ses attributs techniques ne sont pas de la
# prose, mais `alt` (et `title`) en est -- « `alt` en est ABSENT a dessein »
# (accents_canonical_cure._HTML_ATTR_RE). Une balise est donc remplacee par ses
# seules valeurs de prose.
_LINK_TARGET_RE = re.compile(r"\]\([^)]*\)")
_BARE_URL_RE = re.compile(r"\bhttps?://\S+")
# Une balise s'ecrit avec un nom HTML connu, sur une ligne, sans `<` ni `>` avant
# sa fermeture. Un motif ouvert (`<` puis n'importe quoi jusqu'au `>` suivant)
# avalait des paragraphes entiers : « ... (b) SMA200 <SMA50) : Sharpe ... »
# (mesure du 30/12, deux carnets QC). Les parametres generiques hors code inline
# (`<int>`, `<T>`) ne sont pas des balises : ils ne portent aucun jumeau.
_HTML_TAG_RE = re.compile(
    r"</?(?:a|abbr|audio|b|blockquote|br|caption|code|dd|del|details|div|dl|dt|em|"
    r"figcaption|figure|font|h[1-6]|hr|i|iframe|img|ins|kbd|li|mark|ol|p|picture|"
    r"pre|s|section|small|source|span|strong|sub|summary|sup|svg|table|tbody|td|"
    r"tfoot|th|thead|tr|u|ul|video)\b[^<>\n]*>",
    re.IGNORECASE,
)
_HTML_PROSE_ATTR_RE = re.compile(
    r"""\b(?:alt|title|aria-label|placeholder)\s*=\s*(?:"[^"]*"|'[^']*')""",
    re.IGNORECASE,
)


def _strip_accents(s: str) -> str:
    """Remove combining diaeresis marks (NFD, drop category Mn)."""
    return "".join(
        c for c in unicodedata.normalize("NFD", s) if unicodedata.category(c) != "Mn"
    )


# Unaccented forms that are a *legitimately different* French word from their
# accented twin -- an homograph, not a desaccentuation typo. `des` (partitive)
# vs `dès` (since), `sur` (preposition) vs `sûr` (sure), `mesure` (noun) vs
# `mesuré` (participle). The issue named these as the guaranteed false
# positives (16% of the raw ceiling). Add a form here rather than teach the
# detector to read context.
HOMOGRAPH_EXCLUSIONS = {
    "des", "sur", "mesure", "mesures",
    "cote", "cotes", "tache", "taches",
    "marche", "marches", "base", "bases",
    "type", "types", "structure", "structures",
    "analyse", "analyses", "attaque", "attaques",
    "complete", "completes", "utilise", "utilises",
}

# English technical cognats that legitimately survive unaccented in French
# prose. Not defects either (e.g. "l'algorithme de detection").
EN_COGNAT_EXCLUSIONS = {
    "inference", "decision", "decisions", "precision", "reference",
    "references", "regression", "regressions", "detection", "generation",
    "video", "regime", "complete", "algorithm", "implementation",
}

# Formes hesitantes entre participe passe et present (#16638, mesure du 30/12).
# L'unaccentue est le present de l'indicatif ou un nom (« il montre », « la
# borne ») ; l'accentue est le participe (« montré », « borné »). Le jumeau
# accentue traine dans le meme carnet, donc le controle interne les classe
# `auto`, alors que la forme est un present legitime dans la quasi-totalite des
# occurrences (13 formes, 13 146 occurrences `auto` sur origin/main
# `7e774310047f0`, echantillon stratifie de la visite du 28/12). La faute
# n'existe que gouvernee par un auxiliaire (« il a montre », « est calcule ») :
# c'est la seule position ou la forme reste un candidat `auto`. Partout
# ailleurs elle part dans le bac `homograph`, comme `mesure` ou `tache`.
# La cure canonique exclut deja ces formes, pour la meme raison (« sinon la
# cure fabrique un homographe : `trouve`, `calcule`, `charge`, `passe`...
# sont EXCLUS », « elles se cure a la main »,
# `accents_canonical_cure.CONTEXTUAL_PAIRS`).
PARTICIPLE_HESITANT = {
    "montre", "affiche", "porte", "passe", "risque", "compte", "donne",
    "borne", "calcule", "ajoute", "domine", "charge", "explore",
}
# Auxiliaires avoir / etre, formes accentuees ou non (comparees sans accents),
# plus « etant », « ayant » et l'infinitif « etre » : la forme qui les suit est
# un participe (« etant donne », « peut etre calcule »). Les majuscules ne sont
# jamais lues comme un auxiliaire (voir `_governed_by_auxiliary`).
_AUXILIARIES = frozenset({
    "a", "as", "ai", "aie", "ait", "aient", "ayons", "ayez", "ayant",
    "avons", "avez", "ont", "avais", "avait", "avions", "aviez", "avaient",
    "eut", "aurai", "aura", "auras", "aurons", "aurez", "auront", "aurait",
    "aurais", "aurions", "auriez", "auraient",
    "suis", "es", "est", "sommes", "etes", "sont", "etais", "etait", "etions",
    "etiez", "etaient", "fut", "serai", "sera", "seras", "serons", "serez",
    "seront", "serait", "serais", "serions", "seriez", "seraient", "sois",
    "soit", "soyons", "soyez", "soient", "etre", "etant",
})
# Mots admis entre l'auxiliaire et la forme : negation « pas », adverbes, « ete »
# des temps composes, sujets inverses -- « n'a pas montre », « a ete calcule »,
# « a-t-il donne », « est donc calcule ». Aucun determinant ni pronom objet :
# « c'est la borne », « est la charge », « c'est ce qui borne » sont un nom ou
# un present sous copule, pas un participe.
_AUX_BETWEEN = frozenset({
    "pas", "plus", "bien", "mal", "deja", "jamais", "toujours", "souvent",
    "encore", "aussi", "trop", "tres", "si", "rien", "ete", "eu", "alors",
    "donc", "maintenant", "reellement", "explicitement",
    "t", "il", "elle", "ils", "elles", "on", "ce",
})
_AUX_WINDOW = 4  # l'auxiliaire et au plus trois mots entre lui et la forme
# Un mot du contexte ne colle ni a un chiffre ni a une autre lettre : le « a »
# de « 5a compte » est une etiquette. Il ne suit pas non plus une parenthese
# ouvrante : « le cas (a) porte sur » est un libelle de liste.
_CTX_WORD_RE = re.compile(r"(?<![0-9A-Za-zÀ-ÿ(\[])[A-Za-zÀ-ÿ]+")

FR_STOPWORDS = {
    "le", "la", "les", "des", "une", "un", "est", "sont", "pour", "avec",
    "dans", "par", "sur", "que", "qui", "cette", "ces", "ce", "il", "elle",
    "nous", "vous", "ils", "elles", "se", "ne", "pas", "plus", "comme", "ou",
    "si", "mais", "donc", "ainsi", "etre", "avoir", "fait", "faire", "entre",
    "toute", "tout", "meme", "on", "au", "aux", "du", "de", "en", "une",
}
EN_STOPWORDS = {
    "the", "of", "and", "to", "in", "is", "are", "for", "on", "with", "that",
    "it", "as", "at", "by", "an", "be", "this", "from", "or", "we", "they",
    "not", "can", "but", "what", "have", "has", "was", "were", "which", "will",
    "their", "if", "when", "into", "these", "then", "than", "its",
}


def _classify_language(texts: list[str]) -> str:
    """Return 'fr' or 'en' by counting stopword occurrences in the prose."""
    fr = en = 0
    for t in texts:
        for word in _WORD_RE.findall(t):
            w = word.lower()
            if w in FR_STOPWORDS:
                fr += 1
            elif w in EN_STOPWORDS:
                en += 1
    return "fr" if fr >= en else "en"


def _governed_by_auxiliary(text: str, end: int) -> bool:
    """True when an avoir/etre auxiliary governs the token that ends at `end`.

    The auxiliary is looked for among the `_AUX_WINDOW` words left of the form,
    every word in between being one of `_AUX_BETWEEN`. An auxiliary is
    lowercase in the text, as French writes it: in game-theory prose « A donne
    a A », `A` names a player, and `ES` an E-mini future, not the verb. The
    auxiliary `a` never carries an accent: an accented « à » is a preposition,
    and « à charge constante », « le quantile à 5 % passe de » are no fault.
    """
    start = max(0, end - 40)
    left = _CTX_WORD_RE.findall(text[start:end])
    if start > 0 and left:
        left = left[1:]  # le premier mot peut etre coupe par la fenetre
    for tok in reversed(left[-_AUX_WINDOW:]):
        low = _strip_accents(tok).lower()
        if tok.islower() and low in _AUXILIARIES and tok != "à":
            return True
        if low not in _AUX_BETWEEN:
            return False
    return False


def _mask_html_tag(match: "re.Match[str]") -> str:
    """Replace an HTML tag by its prose attribute values (alt, title...)."""
    values = []
    for attr in _HTML_PROSE_ATTR_RE.finditer(match.group(0)):
        value = attr.group(0)
        values.append(value[value.index("=") + 1:].strip())
    return " " + " ".join(values) + " "


def _markdown_texts(nb: dict) -> list[str]:
    """Collect de-coded markdown cell text from a notebook dict."""
    texts = []
    for cell in nb.get("cells", []):
        if cell.get("cell_type") != "markdown":
            continue
        source = cell.get("source", "")
        if isinstance(source, list):
            source = "".join(source)
        text = _CODE_RE.sub(" ", source)
        text = _LINK_TARGET_RE.sub(" ", text)
        text = _BARE_URL_RE.sub(" ", text)
        text = _HTML_TAG_RE.sub(_mask_html_tag, text)
        texts.append(text)
    return texts


def find_candidates(nb: dict) -> dict:
    """Return {language, auto, lexicon, homograph, en_cognat} word->count maps.

    Each bucket maps the *stripped lowercase key* to the number of unaccented
    surface occurrences. `auto` (accented twin present) and `lexicon` (no twin,
    form in the conservative cure dictionary -- the entirely-desaccented
    notebook of #17623) are findings; the other buckets are transparency, not
    defects. The local exclusion lists take precedence over the lexicon: a
    homograph the dictionary wrongly admits (`tache`) must stay silent.
    """
    texts = _markdown_texts(nb)
    # Internal positive control: strip(key) -> an accented surface form.
    accented = {}
    for t in texts:
        for m in _WORD_RE.finditer(t):
            word = m.group(0)
            if word != _strip_accents(word):
                accented.setdefault(_strip_accents(word).lower(), word)

    result = {"language": _classify_language(texts), "auto": {}, "lexicon": {},
              "homograph": {}, "en_cognat": {}}
    if result["language"] != "fr":
        return result

    for t in texts:
        for m in _WORD_RE.finditer(t):
            word = m.group(0)
            if word != _strip_accents(word):
                continue
            key = word.lower()
            excluded = key in HOMOGRAPH_EXCLUSIONS or key in EN_COGNAT_EXCLUSIONS
            # Present legitime d'une forme hesitante : pas un candidat.
            present = (key in PARTICIPLE_HESITANT
                       and not _governed_by_auxiliary(t, m.start()))
            if key in accented:
                if excluded:
                    bucket = "homograph" if key in HOMOGRAPH_EXCLUSIONS else "en_cognat"
                elif present:
                    bucket = "homograph"
                else:
                    bucket = "auto"
                result[bucket][key] = result[bucket].get(key, 0) + 1
            elif key in LEXICON_DEACCENTED and not excluded and not present:
                result["lexicon"][key] = result["lexicon"].get(key, 0) + 1
    return result


def _total(counts: dict) -> int:
    return sum(v for v in counts.values())


def analyze_notebook(path: Path) -> tuple[dict, bool]:
    """Return (result, discovered) -- discovered=False on a vacuous/empty scan."""
    try:
        nb = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise ValueError(f"{path}: cannot read notebook: {exc}")
    result = find_candidates(nb)
    return result, True


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("paths", nargs="*", help="notebook(s) or directory(ies)")
    parser.add_argument("--json", action="store_true", help="emit JSON report")
    parser.add_argument("--fail-on-findings", action="store_true",
                        help="exit 2 when any notebook has auto or lexicon candidates")
    args = parser.parse_args(argv)

    if not args.paths:
        print("error: no path given (a vacuous /0 is never a clean scan)",
              file=sys.stderr)
        return 1

    files: list[Path] = []
    for raw in args.paths:
        p = Path(raw)
        if p.is_dir():
            files.extend(sorted(p.rglob("*.ipynb")))
        elif p.is_file():
            files.append(p)

    if not files:
        print(f"error: no notebooks under {args.paths} (vacuous scan)",
              file=sys.stderr)
        return 1

    report = {}
    exit_code = 0
    for path in files:
        try:
            result, _ = analyze_notebook(path)
        except ValueError as exc:
            print(f"error: {exc}", file=sys.stderr)
            exit_code = 1
            continue
        rel = path.as_posix()
        report[rel] = result
        n_auto = _total(result["auto"])
        n_lex = _total(result["lexicon"])
        n_hom = _total(result["homograph"])
        n_cog = _total(result["en_cognat"])
        n_tot = n_auto + n_hom + n_cog + n_lex
        if not args.json:
            print(f"{n_tot} TOTAL ({n_auto} auto / {n_hom} hom / {n_cog} cog / "
                  f"{n_lex} lex) [{result['language']}], {rel}")
        if (n_auto or n_lex) and args.fail_on_findings:
            exit_code = 2

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
