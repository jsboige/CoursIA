#!/usr/bin/env python3
"""DÉCISION des écarts d'alignement des carnets jumeaux -- module pur (T7 de #26364).

Ce module porte la DÉCISION de l'alignement de structure entre carnets
jumeaux : quels écarts de structure existent entre deux membres d'une
famille, et si chacun d'eux est DÉCLARÉ par le registre ou non. Il ne tient
que des données et des règles pures : il ne lit JAMAIS le disque, n'ouvre
aucune connexion, ne consulte aucune horloge, ne marche aucun arbre git et
n'écrit aucun journal.

L'organe (`scripts/notebook_tools/check_twin_alignment.py`) garde la LECTURE
et les EFFETS : il lit les carnets et les registres, en tire les SIGNATURES
(les sections, les exercices, le nombre d'interprétations, le nombre de
cellules), puis demande ici la décision et rend le rapport.

La frontière est un contrat, pas une intention : elle est vérifiée sur
l'ARBRE SYNTAXTIQUE de ce fichier par
`scripts/tests/test_twin_alignment_gaps.py` (aucun import hors `re`/`typing`,
aucun appel d'I/O, aucun import de l'organe, aucun état global mutable).
L'équivalence avec l'organe d'AVANT est prouvée hors dépôt par le harnais
`/workspace/eq_t7_76/harnais.py`.
"""

from __future__ import annotations

import re
from typing import Any, Mapping, NamedTuple, Sequence

# --- le vocabulaire --------------------------------------------------------

# Une mention de durée : « Introduction (~3 min) » et « Introduction 3 min ».
# Le jumeau qui n'annonce pas de durée n'enseigne pas autre chose : la durée
# est une indication de lecture, pas une section. Elle est donc retirée du
# libellé, sinon deux titres identiques ne matchent jamais.
_DURATION_UNIT = r"(?:min|mins|minute|minutes|h|heure|heures)"
DURATION_PAREN_RE = re.compile(
    rf"\(\s*~?\s*\d+\s*{_DURATION_UNIT}\s*\)", re.IGNORECASE
)
DURATION_SUFFIX_RE = re.compile(
    rf"\s+~?\d+\s*{_DURATION_UNIT}\s*$", re.IGNORECASE
)

# Une clause d'asymétrie de famille : elle déclare que les deux côtés ne
# couvrent pas la même chose. C'est la forme dominante du registre.
FAMILY_ASYMMETRY_RE = re.compile(r"^\s*asym[ée]trie\b", re.IGNORECASE)

# Les mots vides français : ils ne portent pas d'information d'alignement et
# les retirer évite des faux positifs (le mot « la » apparaît partout).
STOPWORDS = frozenset(
    "a au aux avec ce ces dans de des du elle en et eux il je la le les leur lui "
    "ma mais me meme mes moi ne nos notre nous on ou par pas pour qu que qui sa "
    "se ses son sur ta te tes toi ton tu un une vos votre vous c d j l m n s t y "
    "est sont etre plus moins tout tous toute toutes autre autres".split()
)

# Les marqueurs de commentaire à retirer d'un libellé d'exercice.
COMMENT_MARKER_RE = re.compile(r"^\s*(#|//|--|\*)\s*")

# Une déclaration qui cite un nombre de cellules (« Python (54 cellules) ») :
# si ce nombre ne correspond plus au carnet, la déclaration est périmée.
DECLARED_CELL_COUNT_RE = re.compile(
    r"\b(python|c#|csharp|rust)\s*\(\s*(\d+)\s*cellules?\s*\)", re.IGNORECASE
)

_ACCENTS = str.maketrans(
    "àâäéèêëîïôöùûüçÀÂÄÉÈÊËÎÏÔÖÙÛÜÇ", "aaaeeeeiioouuucAAAEEEEIIOOUUUC"
)
_NUMBER_PREFIX_RE = re.compile(r"^\s*(?:\d+(?:\.\d+)*\.?)\s+")
_EXERCISE_MARKER_RE = re.compile(
    r"\bexercices?\s*(?:\d+\s*)?[:\-–]?\s*", re.IGNORECASE
)
_EXERCISE_ORDINAL_RE = re.compile(r"\bexercices?\s*(\d+)", re.IGNORECASE)

# Le seuil d'appariement de deux titres (Jaccard sur les jetons significatifs).
MATCH_THRESHOLD = 0.5


class Vocabulaire(NamedTuple):
    """Les formes que la décision doit reconnaître.

    Ce sont des RÈGLEMENT d'écriture, pas des mesures du monde : ils
    appartiennent à l'organe, qui peut les remplacer (un test les remplace
    pour vérifier qu'une détection mord). Le module les reçoit en paramètre
    plutôt que de les lire dans un état global : il reste pur, et l'organe
    garde la main sur son vocabulaire.
    """

    duration_paren: re.Pattern[str]
    duration_suffix: re.Pattern[str]
    family_asymmetry: re.Pattern[str]


VOCABULAIRE = Vocabulaire(DURATION_PAREN_RE, DURATION_SUFFIX_RE, FAMILY_ASYMMETRY_RE)


# --- la forme canonique des libellés ---------------------------------------

def normalize_title(title: str, *, vocabulaire: Vocabulaire = VOCABULAIRE) -> str:
    """Forme canonique d'un libellé, pour la comparaison entre jumeaux.

    Les numéros de section sont effacés : les deux jumeaux n'ont pas
    forcément le même nombre de sections, donc le même contenu porte des
    numéros différents. Ce qui doit matcher, c'est le CONTENU du libellé.
    Les mentions de durée sont retirées : « Introduction (~3 min) » et
    « Introduction » désignent la même section.
    Les mots vides sont retirés : « Lecture du résultat » et « Lecture des
    résultats » ne partagent que des mots vides, ils ne doivent pas matcher.
    """
    text = _NUMBER_PREFIX_RE.sub("", title.strip())
    text = vocabulaire.duration_paren.sub("", text)
    text = vocabulaire.duration_suffix.sub("", text)
    text = text.translate(_ACCENTS).lower()
    text = re.sub(r"[^a-z0-9 ]+", " ", text)
    words = [w for w in text.split() if w not in STOPWORDS]
    return " ".join(words)


def exercise_key(preview: str, *, vocabulaire: Vocabulaire = VOCABULAIRE) -> str:
    """La clé d'appariement d'un exercice, d'après son libellé.

    Le libellé porte le sujet (« Apprendre mother/2 (la mère) »). La clé est
    ce libellé normalisé, préfixe « Exercice N : » retiré. On ne compare
    JAMAIS des indices de cellules : les deux jumeaux n'ont pas la même
    longueur, un index ne désigne rien de comparable.
    """
    text = COMMENT_MARKER_RE.sub("", preview or "")
    text = _EXERCISE_MARKER_RE.sub("", text)
    return normalize_title(text, vocabulaire=vocabulaire)


def exercise_ordinal(preview: str) -> int | None:
    """Le numéro déclaré d'un exercice, quand il en porte un.

    Un carnet qui ne numérote pas ses exercices ne peut pas être mesuré sur
    la renumérotation : le résultat est `None`, pas un écart.
    """
    match = _EXERCISE_ORDINAL_RE.search(preview or "")
    return int(match.group(1)) if match else None


# --- l'appariement ---------------------------------------------------------

def _tokens(title: str, vocabulaire: Vocabulaire) -> set[str]:
    return set(normalize_title(title, vocabulaire=vocabulaire).split())


def _score(source: str, candidate: str, vocabulaire: Vocabulaire) -> float:
    """Le recouvrement entre deux titres.

    Deux titres sont appariés si l'un contient les jetons de l'autre
    (« Plateau » et « Représentation du plateau »), ou si leur recouvrement
    de Jaccard atteint le seuil.
    """
    src = _tokens(source, vocabulaire)
    cand = _tokens(candidate, vocabulaire)
    if not src or not cand:
        return 0.0
    union = len(src | cand)
    score = len(src & cand) / union if union else 0.0
    if src <= cand or cand <= src:
        score = max(score, MATCH_THRESHOLD)
    return score


def align_titles(
    a: list[str],
    b: list[str],
    *,
    vocabulaire: Vocabulaire = VOCABULAIRE,
) -> tuple[list[tuple[str, str]], list[str], list[str]]:
    """Apparie deux listes de titres.

    Rend les paires appariées, les titres de `a` non appariés et ceux de
    `b` non appariés.

    L'appariement est un **appariement glouton par score décroissant** (et non
    titre par titre) : on classe tous les couples candidats par recouvrement,
    puis on prend les meilleurs un par un en écartant les titres déjà pris.
    Un appariement titre par titre ferait dépendre le résultat de l'ORDRE des
    sections : un titre générique (« Plateau ») consommait alors le candidat
    d'un titre précis, et la paire paraissait divergente à tort.
    """
    candidates: list[tuple[float, int, int]] = []
    for i, source in enumerate(a):
        for j, candidate in enumerate(b):
            score = _score(source, candidate, vocabulaire)
            if score >= MATCH_THRESHOLD:
                candidates.append((score, i, j))
    candidates.sort(key=lambda item: (-item[0], item[1], item[2]))

    taken_a: set[int] = set()
    taken_b: set[int] = set()
    matched: list[tuple[str, str]] = []
    for _score_value, i, j in candidates:
        if i in taken_a or j in taken_b:
            continue
        taken_a.add(i)
        taken_b.add(j)
        matched.append((a[i], b[j]))
    matched.sort(key=lambda pair: a.index(pair[0]))
    unmatched_a = [item for index, item in enumerate(a) if index not in taken_a]
    unmatched_b = [item for index, item in enumerate(b) if index not in taken_b]
    return matched, unmatched_a, unmatched_b


def _order_divergence(a: list[str], b: list[str]) -> bool:
    """Les deux suites contiennent les mêmes éléments, mais dans un autre ordre.

    On ne compare que les éléments COMMUNS : un élément présent d'un seul
    côté est déjà signalé comme écart, il ne doit pas polluer le verdict
    d'ordre.
    """
    common_a = [item for item in a if item in b]
    common_b = [item for item in b if item in a]
    if not common_a or len(set(common_a)) != len(common_a):
        return False
    return common_a != common_b


# --- les déclarations du registre ------------------------------------------

def declared_differences(entry: Mapping[str, Any]) -> list[str]:
    """Les déclarations d'une paire, sous forme de liste de textes."""
    raw = entry.get("known_differences") or []
    if isinstance(raw, str):
        raw = [raw]
    return [item for item in raw if isinstance(item, str)]


def _family_asymmetry(declarations: list[str], vocabulaire: Vocabulaire) -> bool:
    """La paire porte-t-elle une clause d'asymétrie de famille ?

    Une telle clause dit en clair que les deux côtés ne couvrent pas la même
    chose : elle déclare toute divergence de structure de la paire.
    """
    return any(vocabulaire.family_asymmetry.match(text) for text in declarations)


def _mentions(declarations: list[str], needle: str, vocabulaire: Vocabulaire) -> bool:
    """Une déclaration mentionne-t-elle l'élément `needle` ?

    La recherche est par MOT ENTIER, sur la forme normalisée : `backtracking`
    ne doit pas matcher `backtracking_hint`. Un needle trop court (< 4
    caractères) n'est pas searchable : trop de faux positifs.
    """
    if not needle or len(needle) < 4:
        return False
    normalized = normalize_title(needle, vocabulaire=vocabulaire)
    if not normalized:
        return False
    for text in declarations:
        haystack = normalize_title(text, vocabulaire=vocabulaire)
        if re.search(
            rf"(?<![a-z0-9]){re.escape(normalized)}(?![a-z0-9])", haystack
        ):
            return True
    return False


def _mentions_interpretation(declarations: list[str], vocabulaire: Vocabulaire) -> bool:
    """Une déclaration parle-t-elle des interprétations (ou des lectures) ?"""
    for text in declarations:
        haystack = normalize_title(text, vocabulaire=vocabulaire)
        if re.search(r"(?<![a-z0-9])interpretation(?![a-z0-9])", haystack):
            return True
        if re.search(
            r"(?<![a-z0-9])lectures?( des? resultats?| du resultat)?(?![a-z0-9])", haystack
        ):
            return True
    return False


# --- la décision des écarts ------------------------------------------------

def _gap(
    family: Mapping[str, Any],
    label: str,
    item: str,
    present: str,
    absent: str,
    declarations: list[str],
    family_declared: bool,
    vocabulaire: Vocabulaire,
) -> dict[str, Any]:
    """Un écart structurel, avec son statut de déclaration."""
    declared = family_declared or _mentions(declarations, item, vocabulaire)
    return {
        "famille": family["nom"],
        "registre": family["registre"],
        "type": label,
        "cote_present": present,
        "cote_absent": absent,
        "detail": f"{present} porte '{item}', {absent} ne le porte pas",
        "statut": "declare" if declared else "non_declare",
    }


def _stale_declarations(
    family: Mapping[str, Any],
    signatures: Mapping[str, Mapping[str, Any]],
    vocabulaire: Vocabulaire,
) -> list[dict[str, Any]]:
    """Les déclarations qui citent un nombre de cellules périmé.

    Une déclaration « Python (54 cellules) » qui ne correspond plus au carnet
    décrit une réalité qui n'existe plus : la divergence qu'elle déclarait
    peut s'être refermée, ou s'être déplacée. C'est un finding, pas un écart
    de structure.
    """
    gaps: list[dict[str, Any]] = []
    for text in declared_differences(family["entry"]):
        for match in DECLARED_CELL_COUNT_RE.finditer(text):
            side, count = match.group(1).lower(), int(match.group(2))
            key = {"c#": "csharp", "csharp": "csharp", "python": "python",
                   "rust": "rust"}.get(side)
            signature = signatures.get(key) if key else None
            if signature is None:
                continue
            if signature["cellules"] != count:
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "declaration_perimee",
                    "cote_present": key,
                    "cote_absent": "",
                    "detail": (
                        f"la declaration cite {count} cellules pour {key}, "
                        f"le carnet en porte {signature['cellules']}"
                    ),
                    "statut": "non_declare",
                })
    return gaps


def family_gaps(
    family: Mapping[str, Any],
    signatures: Mapping[str, Mapping[str, Any]],
    *,
    vocabulaire: Vocabulaire = VOCABULAIRE,
) -> list[dict[str, Any]]:
    """Les écarts de structure entre les membres d'une famille.

    Pour chaque paire de membres, on compare :
    * les **sections** -- par appariement de titres ;
    * les **exercices** -- par appariement de libellés, plus la
      **renumérotation** ;
    * les **interprétations** -- par leur NOMBRE (une interprétation n'a pas
      de titre propre : son contenu dépend de la sortie qu'elle commente) ;
    * l'**ordre** des sections communes.

    Chaque écart porte son statut : `declare` si une déclaration de la
    paire le couvre, `non_declare` sinon. Seuls les seconds sont des
    findings.

    `signatures` porte les MESURES déjà lues par l'organe : pour chaque
    membre, ses sections, ses exercices, son nombre d'interprétations et son
    nombre de cellules. Le module ne lit rien : il décide sur ce qu'on lui
    donne.
    """
    declarations = declared_differences(family["entry"])
    family_declared = _family_asymmetry(declarations, vocabulaire)
    keys = sorted(signatures)
    gaps: list[dict[str, Any]] = []
    for index, key_a in enumerate(keys):
        for key_b in keys[index + 1:]:
            a, b = signatures[key_a], signatures[key_b]
            matched_s, unmatched_a, unmatched_b = align_titles(
                a["sections"], b["sections"], vocabulaire=vocabulaire)
            for item in unmatched_a:
                gaps.append(_gap(family, "section_absente", item, key_a, key_b,
                                 declarations, family_declared, vocabulaire))
            for item in unmatched_b:
                gaps.append(_gap(family, "section_absente", item, key_b, key_a,
                                 declarations, family_declared, vocabulaire))
            if _order_divergence([m[0] for m in matched_s], [m[1] for m in matched_s]):
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "ordre_divergent",
                    "cote_present": key_a,
                    "cote_absent": key_b,
                    "detail": (
                        f"les sections communes a {key_a} et {key_b} ne sont pas "
                        "dans le meme ordre"
                    ),
                    "statut": "declare" if family_declared else "non_declare",
                })

            keys_a = [e["cle"] for e in a["exercices"]]
            keys_b = [e["cle"] for e in b["exercices"]]
            matched_e, unmatched_ea, unmatched_eb = align_titles(
                keys_a, keys_b, vocabulaire=vocabulaire)
            for item in unmatched_ea:
                gaps.append(_gap(family, "exercice_absent", item, key_a, key_b,
                                 declarations, family_declared, vocabulaire))
            for item in unmatched_eb:
                gaps.append(_gap(family, "exercice_absent", item, key_b, key_a,
                                 declarations, family_declared, vocabulaire))
            index_a = {e["cle"]: e for e in a["exercices"]}
            index_b = {e["cle"]: e for e in b["exercices"]}
            for left, right in matched_e:
                num_a = index_a[left]["numero"]
                num_b = index_b[right]["numero"]
                if num_a is not None and num_b is not None and num_a != num_b:
                    declared = family_declared or _mentions(
                        declarations, left, vocabulaire)
                    gaps.append({
                        "famille": family["nom"],
                        "registre": family["registre"],
                        "type": "exercice_renumerote",
                        "cote_present": key_a,
                        "cote_absent": key_b,
                        "detail": (
                            f"l'exercice '{left}' porte le numero {num_a} chez "
                            f"{key_a} et le numero {num_b} chez {key_b}"
                        ),
                        "statut": "declare" if declared else "non_declare",
                    })

            if a["interpretations"] != b["interpretations"]:
                declared = family_declared or _mentions_interpretation(
                    declarations, vocabulaire)
                gaps.append({
                    "famille": family["nom"],
                    "registre": family["registre"],
                    "type": "interpretation_ecart",
                    "cote_present": key_a,
                    "cote_absent": key_b,
                    "detail": (
                        f"{key_a} porte {a['interpretations']} interpretation(s), "
                        f"{key_b} en porte {b['interpretations']}"
                    ),
                    "statut": "declare" if declared else "non_declare",
                })
    gaps.extend(_stale_declarations(family, signatures, vocabulaire))
    return gaps


# --- le relevé -------------------------------------------------------------

def _measure_pair(
    key_a: str,
    key_b: str,
    a: Mapping[str, Any],
    b: Mapping[str, Any],
    vocabulaire: Vocabulaire,
) -> dict[str, Any]:
    """Les mesures d'une paire de membres, sans les écarts."""
    matched_s, unmatched_a, unmatched_b = align_titles(
        a["sections"], b["sections"], vocabulaire=vocabulaire)
    keys_a = [e["cle"] for e in a["exercices"]]
    keys_b = [e["cle"] for e in b["exercices"]]
    matched_e, unmatched_ea, unmatched_eb = align_titles(
        keys_a, keys_b, vocabulaire=vocabulaire)
    return {
        "cotes": [key_a, key_b],
        "sections": {
            key_a: len(a["sections"]), key_b: len(b["sections"]),
            "appariees": len(matched_s),
            "non_apparies": len(unmatched_a) + len(unmatched_b),
        },
        "exercices": {
            key_a: len(a["exercices"]), key_b: len(b["exercices"]),
            # La clé du bloc `exercices` est orthographiée « apparies » (celle
            # du bloc `sections` est « appariees ») : c'est le PAQUET
            # OBSERVABLE de l'organe d'AVANT, on le garde tel quel. Le
            # corriger changerait la sortie JSON pour ses consommateurs --
            # ce n'est pas le lieu.
            "apparies": len(matched_e),
            "non_apparies": len(unmatched_ea) + len(unmatched_eb),
        },
        "interpretations": {key_a: a["interpretations"], key_b: b["interpretations"]},
    }


def _par_type(gaps: list[dict[str, Any]]) -> dict[str, int]:
    counts: dict[str, int] = {}
    for gap in gaps:
        counts[gap["type"]] = counts.get(gap["type"], 0) + 1
    return dict(sorted(counts.items()))


def build_report(
    familles: Sequence[Mapping[str, Any]],
    *,
    vocabulaire: Vocabulaire = VOCABULAIRE,
) -> dict[str, Any]:
    """Le relevé sur une liste de familles, à partir de ce qui est déjà lu.

    Chaque entrée de `familles` porte la famille (`family`), ses écarts
    (`gaps`) et les signatures de ses membres (`signatures`) -- l'organe a
    lu les carnets, le module décide. Une famille sans aucun écart n'est pas
    décrite : elle ne figure ni dans `familles` ni dans les totaux.
    """
    gaps: list[dict[str, Any]] = []
    per_family: list[dict[str, Any]] = []
    for entree in familles:
        family = entree["family"]
        here = list(entree["gaps"])
        gaps.extend(here)
        undeclared = [g for g in here if g["statut"] == "non_declare"]
        if not here:
            continue
        signatures = {
            key: value for key, value in entree["signatures"].items() if value
        }
        keys = sorted(signatures)
        paires = []
        for index, key_a in enumerate(keys):
            for key_b in keys[index + 1:]:
                paires.append(_measure_pair(
                    key_a, key_b, signatures[key_a], signatures[key_b], vocabulaire))
        per_family.append({
            "famille": family["nom"],
            "registre": family["registre"],
            "membres": family["membres"],
            "verdict": "divergence_non_declaree" if undeclared else "divergence_declaree",
            "ecarts_declares": len([g for g in here if g["statut"] == "declare"]),
            "ecarts_non_declares": len(undeclared),
            "non_declares": undeclared,
            "paires": paires,
        })
    undeclared_all = [g for g in gaps if g["statut"] == "non_declare"]
    return {
        "total_familles": len(familles),
        "familles_avec_ecart": len(per_family),
        "familles_non_alignees": len(
            [f for f in per_family if f["verdict"] == "divergence_non_declaree"]),
        "ecarts_total": len(gaps),
        "ecarts_declares": len([g for g in gaps if g["statut"] == "declare"]),
        "ecarts_non_declares": len(undeclared_all),
        "par_type": _par_type(undeclared_all),
        "familles": per_family,
    }
