#!/usr/bin/env python3
"""Confrontation des affirmations universelles (etiquettes de vainqueur)
aux resultats des cellules voisines -- module PUR et teste.

Calibrage CI de la campagne d'audit #32488 (dispatch coordinateur du
16/12/2026, « temoin aveugle »). Cas fondateur : Tweety-02-Basic-Logics-
Python -- la table markdown de la cell 23 declare « Pigeonhole : CaDiCaL »
et « Latin Square : Glucose » comme vainqueurs, alors que la sortie
commitee de la cell 22 calcule « Pigeonhole : MiniSat le plus rapide »
et « Latin Square : CaDiCaL le plus rapide » (et « Victoires :
CaDiCaL=1, Glucose=0, MiniSat=2 »). La table et la sortie se contredisent
sur 2 lignes sur 3.

Ce module est PUR : il recoit du texte ou des structures deja lues et rend
des structures. Il ne lit aucun fichier, n'appelle aucun reseau, n'ecrit
rien. Le verdict (CONTRADICTION / CLEAN) est rendu comme structure ; les
codes de sortie et le rendu vivent dans l'organe
`scripts/check_universal_claims_output.py`.

La fleche est a sens unique : l'organe et les tests relisent les memes
noms ici -- une seule definition, deux consommateurs, jamais deux copies
qui divergeraient.

Perimetre de la tranche 1 (calibrage #32488) :
* les etiquettes de « vainqueur » dans les tables markdown (colonnes
  « Vainqueur » / « Winner » / « Gagnant ») ;
* les preuves dans les sorties des cellules de code voisines : lignes de
  vainqueur explicites (« X le plus rapide ») et lignes de metrique par
  entite groupees par instance (« cadical195 : UNSAT 425.60ms »).

Perimetre de la tranche 2 (calibrage #32488) :
* les quantificateurs de prose (« tous », « aucune », « jamais »,
  « toujours », « chaque », « le seul », « aucun cas ») : une cellule
  markdown affirme l'absence ou la presence universelle d'une issue
  observable (erreur, echec, exception) que la sortie committée d'une
  cellule de code voisine contredit ;
* les contradictions markdown-contre-markdown (cas SL-01, cellules 59 et
  60) : une table de comparaison oppose deux entites sur un critere et une
  autre cellule markdown affirme que les deux partagent la limite negative
  sur ce meme critere, sans sortie de code impliquee.

Aucun carnet n'est re-execute : seules les sorties deja commitees sont lues.
La precision prime sur le rappel -- une preuve absente ou ambigue = silence.
"""
from __future__ import annotations

import re
import unicodedata

from markdown_claims_quantitative import _output_text

# Nombre de cellules de code precedentes a Considerer comme « voisines ».
WINDOW = 3

# Nature d'un constat (relue par l'organe, jamais redefinie ailleurs).
KIND_WINNER = "winner"
KIND_QUANTIFIER = "quantifier"
KIND_MARKDOWN = "markdown_markdown"

# Unites de temps : une metrique en ms/s/sec se lit a la MINIMALE
# (le plus rapide gagne). Toute autre unite (ou unite inconnue) n'est
# pas classable par cet organe -- il se tait plutot que de deviner.
_TIME_UNITS = {"ms", "s", "sec"}

# Conversion vers une unite commune (ms) avant comparaison (revu #32527) :
# « 1 s » vaut 1000 ms -- minimiser les nombres bruts donnerait 1 < 500
# et proclamerait vainqueur un entite dont « 1 s » est plus lent qu'un
# « 500 ms ». Les unites doivent etre normalisees avant le minimum.
_UNIT_TO_MS = {"ms": 1.0, "s": 1000.0, "sec": 1000.0}

# Statuts d'echec : une entite en echec n'est pas candidate a la victoire
# (revu #32527). SAT/UNSAT/OK sont des resultats valides.
_FAIL_STATUSES = {"FAIL", "ERROR", "TIMEOUT"}

# En-tete de colonne « vainqueur » (acccents retires par _deaccent).
_WINNER_HEADER_RE = re.compile(
    r"^(vainqueur|vainqueure|winner|gagnant|gagnante)\b", re.IGNORECASE
)

# Ligne de vainqueur explicite calculee par le carnet lui-meme :
#   - Pigeonhole (UNSAT): MiniSat le plus rapide (335.42ms)
#   - Latin Square 13x13: CaDiCaL le plus rapide (2.62ms)
# « le plus lent » n'est PAS une formulation de victoire (revue #32527) :
# elle designe l'entite la plus lente, l'inverse du vainqueur.
_EXPLICIT_WINNER_RE = re.compile(
    r"^\s*[-*]?\s*(?P<instance>.+?)\s*:\s*(?P<entity>.+?)\s+"
    r"le plus (?:rapide|precis|precie|exact)\b",
    re.IGNORECASE,
)
# Formes verbees : « X gagne », « X remporte », « X wins » (la forme
# documentee « wins » doit matcher -- revu #32527 : « winne?rs? » seul
# exigeait le double n de « winner »).
_EXPLICIT_WINNER_VERB_RE = re.compile(
    r"^\s*[-*]?\s*(?P<instance>.+?)\s*:\s*(?P<entity>.+?)\s+"
    r"(?:gagne|remporte|wins|winne?rs?)\b",
    re.IGNORECASE,
)

# Ligne de metrique par entite, sous un en-tete de groupe :
#     cadical195  : UNSAT   425.60ms
# Le statut est capture (revu #32527) : FAIL/ERROR/TIMEOUT sont exclus
# de la victoire (une entite en echec ne peut pas etre « la plus rapide »).
_METRIC_ROW_RE = re.compile(
    r"^\s+(?P<entity>\S+)\s*:\s*(?P<status>SAT|UNSAT|OK|FAIL|ERROR|TIMEOUT)?\s*"
    r"(?P<value>\d+(?:[.,]\d+)?)\s*(?P<unit>ms|sec|s)?\s*$",
    re.IGNORECASE,
)

# En-tete de groupe d'instances dans une sortie :
#   --- Test 1: Pigeonhole 9->8 (UNSAT crafted) ---
#   === Section ===
_GROUP_HEADER_RE = re.compile(
    r"^\s*[-=]{3,}\s*(?:Test\s*\d*\s*[:.]?\s*)?(?P<instance>.+?)\s*[-=]{3,}\s*$",
    re.IGNORECASE,
)

# Motifs trop generiques pour designer une instance (brouillage).
_STOP_TOKENS = {
    "unsat", "sat", "test", "tests", "crafted", "instance", "probleme",
    "var", "vars", "cl", "clauses", "combinatoire", "geometrique",
    "geometre", "rapide", "lent", "lente", "solveur", "solveurs",
}


def _deaccent(s: str) -> str:
    """Retire les diacritiques : « Precis » -> « Precis », « Geometrique »."""
    return "".join(
        c for c in unicodedata.normalize("NFD", s)
        if unicodedata.category(c) != "Mn"
    )


def _clean_label(s: str) -> str:
    """Retire les ornements markdown : **, backticks, espaces de bord."""
    s = s.strip()
    s = re.sub(r"\*\*(.*?)\*\*", r"\1", s)
    s = s.replace("`", "")
    return s.strip()


def normalize_entity(s: str) -> str:
    """Forme comparable d'un nom d'entite.

    « CaDiCaL », « cadical195 », « **MiniSat** » et « MiniSat (2.12ms) »
    se reduisent a une chaine alphanumerique minuscule, sans la version
    collee : « cadical », « minisat ». La comparaison est ainsi insensible
    a la casse, aux accents, aux ornements markdown et a la version.
    """
    s = _deaccent(_clean_label(s)).lower()
    s = re.sub(r"\(.*?\)", " ", s)
    s = re.sub(r"[^a-z0-9]+", "", s)
    # Suffixe de version (2 chiffres ou plus) : « cadical195 » -> « cadical »,
    # « glucose42 » -> « glucose ». Un chiffre seul est un nom (« s1 », « z3 »),
    # pas une version : il est conserve.
    s = re.sub(r"\d{2,}$", "", s)
    return s


def instance_tokens(s: str) -> set[str]:
    """Tokens significatifs d'une instance, pour le rapprochement flou.

    « Pigeonhole 9->8 (UNSAT) » et « Pigeonhole (UNSAT) » partagent
    « pigeonhole » : ce sont la meme instance. Les motifs de brouillage
    (unsat, sat, test, ...) sont retires.
    """
    s = _deaccent(_clean_label(s)).lower()
    s = s.replace("→", "->").replace("×", "x")
    tokens = re.findall(r"[a-z0-9][a-z0-9-]*", s)
    return {t for t in tokens if len(t) >= 3 and t not in _STOP_TOKENS}


def _qualifier_tokens(tokens: set[str]) -> set[str]:
    """Tokens porteurs d'un qualificatif numerique (« 9x9 », « 13x13 »,
    « 35-queens ») : ils designent la taille ou la version d'une instance."""
    return {t for t in tokens if any(c.isdigit() for c in t)}


def instances_match(claim_instance: str, evidence_instance: str) -> bool:
    """Deux instances designent-elles la meme chose ? (intersection de
    tokens significatifs ; un ensemble vide ne matche jamais.)

    Correspondance precise (revu #32527) : si les deux instances portent
    des qualificatifs numeriques DIFFERENTS (« Latin Square 9x9 » contre
    « Latin Square 13x13 »), ce sont deux instances distinctes -- on ne
    melange pas les groupes, meme si le nom de famille est partage. Un
    qualificatif d'un seul cote (« Pigeonhole 9->8 » contre « Pigeonhole »)
    n'est pas un conflit : le rapprochement flou reste permis.
    """
    a = instance_tokens(claim_instance)
    b = instance_tokens(evidence_instance)
    if not a or not b:
        return False
    if not (a & b):
        return False
    qa = _qualifier_tokens(a)
    qb = _qualifier_tokens(b)
    if qa and qb and qa.isdisjoint(qb):
        return False
    return True


def _strip_fenced_blocks(src: str) -> str:
    """Retire les blocs ``` : une table y est un exemple, pas une affirmation."""
    out: list[str] = []
    in_fence = False
    for line in src.splitlines():
        if line.lstrip().startswith("```"):
            in_fence = not in_fence
            continue
        if not in_fence:
            out.append(line)
    return "\n".join(out)


def _table_blocks(src: str) -> list[list[str]]:
    """Blocs de lignes consecutives commencant par « | »."""
    blocks: list[list[str]] = []
    current: list[str] = []
    for line in src.splitlines():
        if line.lstrip().startswith("|"):
            current.append(line)
        elif current:
            blocks.append(current)
            current = []
    if current:
        blocks.append(current)
    return blocks


def _split_row(line: str) -> list[str]:
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|") and not s.endswith("\\|"):
        s = s[:-1]
    return [c.strip() for c in re.split(r"(?<!\\)\|", s)]


def _is_separator_row(cells: list[str]) -> bool:
    non_empty = [c for c in cells if c.strip()]
    if not non_empty:
        return False
    return all(re.fullmatch(r":?-{2,}:?", c.strip()) for c in non_empty)


def _label_like(declared: str) -> bool:
    """Une etiquette de vainqueur est un nom, pas une phrase : au plus
    trois mots, au plus 40 caracteres."""
    words = declared.split()
    return 1 <= len(words) <= 3 and len(declared) <= 40


def extract_winner_claims(src: str, cell_idx: int) -> list[dict]:
    """Tables markdown avec une colonne « Vainqueur »/« Winner » : une
    affirmation par ligne (instance, vainqueur declare)."""
    claims: list[dict] = []
    src = _strip_fenced_blocks(src)
    for block in _table_blocks(src):
        if len(block) < 2:
            continue
        header = _split_row(block[0])
        winner_col: int | None = None
        for i, h in enumerate(header):
            if _WINNER_HEADER_RE.match(_clean_label(h)):
                winner_col = i
                break
        if winner_col is None:
            continue
        for row in block[1:]:
            cells = _split_row(row)
            if _is_separator_row(cells):
                continue
            if len(cells) <= winner_col:
                continue
            instance = _clean_label(cells[0])
            declared = _clean_label(cells[winner_col])
            if not instance or not declared:
                continue
            if declared in {"-", "--", "—", "n/a", "N/A"}:
                continue
            if not _label_like(declared):
                continue
            claims.append({
                "cell_idx": cell_idx,
                "instance": instance,
                "declared": declared,
                "declared_norm": normalize_entity(declared),
            })
    return claims


def _parse_value(raw: str) -> float:
    return float(raw.replace(",", "."))


def extract_evidence(output: str, cell_idx: int) -> list[dict]:
    """Preuves d'une sortie de cellule de code :
    * lignes de vainqueur explicites (« X le plus rapide ») ;
    * lignes de metrique par entite, rattachees a l'instance du groupe.
    """
    evidence: list[dict] = []
    current_instance: str | None = None
    for line in output.splitlines():
        header = _GROUP_HEADER_RE.match(line)
        if header:
            current_instance = header.group("instance").strip()
            continue
        for rx in (_EXPLICIT_WINNER_RE, _EXPLICIT_WINNER_VERB_RE):
            m = rx.match(line)
            if m:
                evidence.append({
                    "kind": "explicit",
                    "cell_idx": cell_idx,
                    "instance": m.group("instance").strip(),
                    "entity": m.group("entity").strip(),
                })
                break
        else:
            m = _METRIC_ROW_RE.match(line)
            if m and current_instance is not None:
                unit = (m.group("unit") or "").lower() or None
                status = (m.group("status") or "").upper() or None
                evidence.append({
                    "kind": "metric",
                    "cell_idx": cell_idx,
                    "instance": current_instance,
                    "entity": m.group("entity"),
                    "value": _parse_value(m.group("value")),
                    "unit": unit,
                    "status": status,
                })
    return evidence


def _best_entity(metrics: list[dict]) -> str | None:
    """Meilleure entite d'un groupe de metriques. Ne rend une reponse que
    si les metriques valides sont toutes des temps (donc au minimum) et
    s'il n'y a pas d'egalite -- sinon l'organe se tait.

    Les statuts d'echec (FAIL/ERROR/TIMEOUT) sont exclus de la course
    (revu #32527) : une entite en echec ne peut pas etre « la plus
    rapide ». Les unites sont normalisees en ms avant comparaison :
    « 1 s » (1000 ms) ne bat pas « 500 ms ».
    """
    valid = [
        m for m in metrics
        if (m.get("status") or "") not in _FAIL_STATUSES
    ]
    if not valid:
        return None
    for m in valid:
        if m["unit"] not in _TIME_UNITS:
            return None
    values = [m["value"] * _UNIT_TO_MS[m["unit"]] for m in valid]
    best = min(values)
    winners = {m["entity"] for m, v in zip(valid, values) if v == best}
    if len(winners) != 1:
        return None
    return winners.pop()


def compare_claims(claims: list[dict], evidence: list[dict]) -> list[dict]:
    """Confronte chaque affirmation aux preuves de l'instance correspondante.

    Une preuve explicite (« X le plus rapide ») prime ; a defaut, la
    meilleure entite est calculee sur les lignes de metrique. Sans
    preuve, l'affirmation n'est PAS signalee (precision > rappel en
    tranche 1). Une contradiction = le vainqueur declare n'est pas le
    vainqueur de la sortie.

    Abstention (revu #32527) : si plusieurs preuves explicites matchent
    avec des winners DIFFERENTS, l'affirmation est ambigue -- on se
    tait. De meme, le calcul ne melange pas les groupes : il exige un
    seul groupe d'instances matchant (zero ou deux groupes = abstention).
    """
    findings: list[dict] = []
    for claim in claims:
        actual: str | None = None
        source: str | None = None
        explicit = [
            ev for ev in evidence
            if ev["kind"] == "explicit"
            and instances_match(claim["instance"], ev["instance"])
        ]
        if explicit:
            entities = {normalize_entity(ev["entity"]) for ev in explicit}
            if len(entities) == 1:
                actual = explicit[0]["entity"]
                source = "explicit"
            # Sinon : plusieurs winners explicites distincts -> ambigu, silence.
        if actual is None and not explicit:
            groups: dict[str, list[dict]] = {}
            for ev in evidence:
                if (
                    ev["kind"] == "metric"
                    and instances_match(claim["instance"], ev["instance"])
                ):
                    groups.setdefault(ev["instance"], []).append(ev)
            if len(groups) == 1:
                best = _best_entity(next(iter(groups.values())))
                if best is not None:
                    actual = best
                    source = "computed"
            # Sinon : zero ou plusieurs groupes -> on ne melange pas.
        if actual is None:
            continue
        if normalize_entity(actual) == claim["declared_norm"]:
            continue
        findings.append({
            "kind": KIND_WINNER,
            "cell_idx": claim["cell_idx"],
            "instance": claim["instance"],
            "declared": claim["declared"],
            "actual": actual,
            "source": source,
        })
    return findings


# --- Tranche 2, classe 1 : QUANTIFICATEURS DE PROSE ------------------------
# La prose affirme un quantificateur sur une issue observable (« aucune
# erreur », « tous les tests passent », « le seul echec ») ; la sortie
# committée d'une cellule de code voisine montre le contraire. Le
# quantificateur et l'issue doivent etre dans la meme proposition bornee.
# Une table markdown est ignoree : elle porte d'autres classes d'affirmations.

# Quantificateurs negatifs : la prose nie l'issue (« aucune erreur »).
_NEG_QUANTIFIERS = frozenset(
    {"aucun", "aucune", "aucuns", "aucunes", "jamais", "sans", "zero"}
)
# Quantificateurs universels positifs.
_POS_QUANTIFIERS = frozenset(
    {"tous", "toutes", "chaque", "chacun", "chacune", "toujours"}
)
# Quantificateurs de cardinalite (« le seul echec ») : traites a part.
_SINGLETON_RE = re.compile(r"^(?:le seul|la seule|l'unique)\b")

# Issues d'echec observables ; toute autre issue reconnue est un succes.
_FAILURE_OUTCOMES = frozenset({
    "erreur", "erreurs", "echec", "echecs", "exception", "exceptions",
    "timeout", "timeouts", "crash", "crashs", "plantage", "plantages",
    "traceback", "tracebacks",
})

# Quantificateur suivi, dans la meme proposition, d'une issue observable.
# Le texte analyse est prealablement desaccentue et mis en minuscules ; la
# fenetre est bornee a 40 caracteres et coupee aux separateurs de proposition.
_QUANTIFIER_CLAIM_RE = re.compile(
    r"(?P<q>aucunes?|aucuns?|jamais|sans|zero|le\s+seul|la\s+seule|l'unique"
    r"|tous|toutes|chaque|chacun(?:e)?|toujours)\b"
    r"[^.;:!?|]{0,40}?"
    r"(?P<out>erreurs?|echecs?|exceptions?|timeouts?|crashs?|plantages?"
    r"|tracebacks?|valides?|reussis?(?:e|es|s)?|reussit|reussissent"
    r"|passent?|corrects?|correctes?|conformes?|vrais?|vraies?"
    r"|consistants?|consistantes?)\b"
)

# Marqueur d'echec explicite dans une sortie committée. Le prefixe
# alphanumerique interdit de confondre un identifiant (« trueError ») avec
# un nom d'exception.
_FAILURE_MARKER_RE = re.compile(
    r"(?:Traceback \(most recent call last\)"
    r"|(?<![A-Za-z])[A-Z][A-Za-z0-9_]*(?:Error|Exception)\s*:"
    r"|^\s*(?:FAILED|FAIL\s*[:!]|ERROR\b|ECHEC\b|ÉCHEC\b))",
    re.MULTILINE,
)

# Comptage explicite d'issues imprime par la sortie : « 2 erreurs », « 0 echec ».
_OUTCOME_COUNT_RE = re.compile(
    r"(?<![\w.])(?P<count>\d+)\s+(?:erreurs?|echecs?|exceptions?|timeouts?)\b",
    re.IGNORECASE,
)


def _deaccent_lower(s: str) -> str:
    """Forme de travail d'un texte : sans diacritiques, en minuscules."""
    return _deaccent(s).lower()


def _md_sentences(src: str) -> list[str]:
    """Phrases de prose : blocs clotures et lignes de table retires, puis
    decoupage par phrase (une issue d'une autre phrase n'est pas appariee)."""
    sentences: list[str] = []
    for line in _strip_fenced_blocks(src).splitlines():
        if line.lstrip().startswith("|"):
            continue
        parts = re.split(r"(?<=[.!?])\s+", line.strip())
        sentences.extend(p.strip() for p in parts if p.strip())
    return sentences


def _quantifier_claim_type(quantifier: str, outcome: str) -> str | None:
    """absence_failure (pas d'issue attendue), failure_expected (issue
    attendue), single_failure (cardinalite exacte), ou None si non
    confrontable (par exemple « le seul valide »)."""
    failure = outcome in _FAILURE_OUTCOMES
    if _SINGLETON_RE.match(quantifier):
        return "single_failure" if failure else None
    if quantifier in _NEG_QUANTIFIERS:
        return "absence_failure" if failure else "failure_expected"
    if quantifier in _POS_QUANTIFIERS:
        return "absence_failure" if not failure else "failure_expected"
    return None


def extract_quantifier_claims(src: str, cell_idx: int) -> list[dict]:
    """Affirmations quantifiees confrontables a une sortie de code."""
    claims: list[dict] = []
    for sentence in _md_sentences(src):
        low = _deaccent_lower(sentence)
        for clause in re.split(r"[;:!?]", low):
            for match in _QUANTIFIER_CLAIM_RE.finditer(clause):
                quantifier = re.sub(r"\s+", " ", match.group("q")).strip()
                outcome = match.group("out")
                claim_type = _quantifier_claim_type(quantifier, outcome)
                if claim_type is not None:
                    claims.append({
                        "kind": KIND_QUANTIFIER, "cell_idx": cell_idx,
                        "quantifier": quantifier, "outcome": outcome,
                        "claim_type": claim_type, "sentence": sentence})
    return claims


def extract_outcome_evidence(output: str, cell_idx: int) -> list[dict]:
    """Preuves d'issues : marqueurs d'echec explicites et comptages imprimes."""
    evidence: list[dict] = []
    if not isinstance(output, str) or not output:
        return evidence
    for line in output.splitlines():
        excerpt = line.strip()[:160]
        if _FAILURE_MARKER_RE.search(line):
            evidence.append({"kind": "failure_marker",
                             "cell_idx": cell_idx, "line": excerpt})
        for match in _OUTCOME_COUNT_RE.finditer(_deaccent(line)):
            evidence.append({"kind": "count", "cell_idx": cell_idx,
                             "count": int(match.group("count")),
                             "line": excerpt})
    return evidence


def compare_quantifier_claims(claims: list[dict], evidence: list[dict]) -> list[dict]:
    """Confronte les affirmations quantifiees aux issues de la sortie voisine.

    Abstention : une sortie sans marqueur n'est pas une preuve d'absence ;
    seule une preuve positive (marqueur d'echec, comptage imprime different
    de l'attente) produit un constat.
    """
    def contradicts(claim_type: str, ev: dict) -> bool:
        if claim_type == "absence_failure":
            return ev["kind"] == "failure_marker" or (ev["kind"] == "count" and ev["count"] > 0)
        if claim_type == "failure_expected":
            return ev["kind"] == "count" and ev["count"] == 0
        if claim_type == "single_failure":
            return ev["kind"] == "count" and ev["count"] != 1
        return False

    findings: list[dict] = []
    for claim in claims:
        claim_type = claim["claim_type"]
        contradicted = next(
            (ev for ev in evidence if contradicts(claim_type, ev)), None
        )
        if contradicted is None:
            continue
        findings.append({
            "kind": KIND_QUANTIFIER, "cell_idx": claim["cell_idx"],
            "quantifier": claim["quantifier"], "outcome": claim["outcome"],
            "claim_type": claim_type, "declared": claim["sentence"][:160],
            "actual": contradicted["line"], "source": "output",
            "evidence_cell_idx": contradicted["cell_idx"],
        })
    return findings


# --- Tranche 2, classe 2 : MARKDOWN CONTRE MARKDOWN (cas SL-01) ------------
# SL-01 cellules 59 et 60 : la table « Comparaison CBH vs Version Space »
# declare « Bruit | Robuste (peut revenir) | Fragile (VS vide) » et la prose
# affirme que « les deux approches partagent des limites fondamentales : la
# fragilite face au bruit ». Le controle est etroit : table a trois colonnes
# aux poles opposes (listes fermees) + phrase d'une AUTRE cellule attribuant
# la limite aux deux entites, mot du critere et mot negatif a portee bornee.

# Poles de la table de comparaison : listes fermees, choisies sur le corpus.
_POLARITY_POSITIVE = frozenset({
    "robuste", "fiable", "toujours", "oui", "possible", "vrai", "vraie",
    "vrais", "vraies", "converge", "convergent", "termine", "exact",
    "complet", "complete", "garanti", "stable", "conserve", "supporte",
    "admissible",
})
_POLARITY_NEGATIVE_PREFIXES = (
    "fragil", "instab", "jamais", "impossib", "non", "faux", "fausse",
    "diverg", "boucl", "inexact", "incomplet", "incomplete", "echou",
    "echec", "perdu", "perdue", "vide", "effondr", "limit", "incapac",
    "contredit", "refut",
)
# Marqueur collectif : « les deux approches ... » ou « toutes deux ». « les
# deux frontieres » ne designe pas les deux entites et ne declenche rien.
_COLLECTIVE_STATEMENT_RE = re.compile(
    r"\b(?:les deux (?:approches|methodes|algorithmes|modeles|familles"
    r"|techniques|strategies|systemes|processus|classifieurs|heuristiques)"
    r"|toutes? deux|tous deux)\b"
)
# Fenetre maximale (caracteres) entre le mot negatif et le mot du critere.
_SHARED_NEGATIVE_WINDOW = 40


def _has_negative_word(low: str) -> bool:
    """La phrase porte-t-elle un mot de polarite negative ?"""
    words = re.findall(r"[a-z]+", low)
    return any(w.startswith(p) for w in words for p in _POLARITY_NEGATIVE_PREFIXES)


def _row_polarity(text: str) -> str | None:
    """Pole positif ou negatif d'une cellule de table, ou None si ambigu."""
    low = _deaccent_lower(text)
    positive = any(w in _POLARITY_POSITIVE for w in re.findall(r"[a-z]+", low))
    negative = _has_negative_word(low)
    if positive == negative:
        return None
    return "POS" if positive else "NEG"


def extract_comparison_rows(src: str, cell_idx: int) -> list[dict]:
    """Lignes d'une table a trois colonnes (critere, entite A, entite B) ou
    les deux entites portent des poles opposes."""
    rows: list[dict] = []
    for block in _table_blocks(_strip_fenced_blocks(src)):
        header = _split_row(block[0]) if block else []
        if len(block) < 3 or len(header) != 3:
            continue
        if not all(_label_like(_clean_label(h)) for h in header):
            continue
        for line in block[1:]:
            cells = _split_row(line)
            if len(cells) != 3 or _is_separator_row(cells):
                continue
            if not all(_label_like(_clean_label(c)) for c in cells):
                continue
            criterion, value_a, value_b = [_clean_label(c) for c in cells]
            polarity_a = _row_polarity(value_a)
            polarity_b = _row_polarity(value_b)
            if polarity_a is None or polarity_b is None or polarity_a == polarity_b:
                continue
            rows.append({
                "cell_idx": cell_idx, "criterion": criterion,
                "entity_a": _clean_label(header[1]),
                "entity_b": _clean_label(header[2]),
                "value_a": value_a, "value_b": value_b,
                "polarity_a": polarity_a, "polarity_b": polarity_b,
            })
    return rows


def extract_shared_statements(src: str, cell_idx: int) -> list[dict]:
    """Phrases qui attribuent une limite aux DEUX entites comparees."""
    statements: list[dict] = []
    for sentence in _md_sentences(src):
        low = _deaccent_lower(sentence)
        if _COLLECTIVE_STATEMENT_RE.search(low):
            statements.append({"cell_idx": cell_idx, "sentence": sentence,
                               "low": low})
    return statements


def _negative_word_positions(low: str) -> list[int]:
    """Positions des mots de polarite negative d'une phrase deja normalisee."""
    return [
        m.start() for m in re.finditer(r"\b[a-z]+\b", low)
        if any(m.group(0).startswith(p) for p in _POLARITY_NEGATIVE_PREFIXES)
    ]


def compare_markdown_cells(rows: list[dict], statements: list[dict]) -> list[dict]:
    """Si une autre cellule affirme que les deux entites partagent la limite
    negative sur ce critere, l'entite que la table declarait positive est
    contredite."""
    findings: list[dict] = []
    for row in rows:
        words = re.findall(r"[a-z]+", _deaccent_lower(row["criterion"]))
        criterion_tokens = [w for w in words if len(w) >= 4]
        if not criterion_tokens:
            continue
        for statement in statements:
            if statement["cell_idx"] == row["cell_idx"]:
                continue
            low = statement["low"]
            criterion_hits = [
                m.start() for token in criterion_tokens
                for m in re.finditer(r"\b" + re.escape(token), low)
            ]
            if not criterion_hits:
                continue
            negative_hits = _negative_word_positions(low)
            if not negative_hits:
                continue
            distance = min(
                abs(c - n) for c in criterion_hits for n in negative_hits
            )
            if distance > _SHARED_NEGATIVE_WINDOW:
                continue
            side = ("entity_a", "value_a") if row["polarity_a"] == "POS" else (
                "entity_b", "value_b")
            entity, value = row[side[0]], row[side[1]]
            findings.append({
                "kind": KIND_MARKDOWN, "cell_idx": row["cell_idx"],
                "other_cell_idx": statement["cell_idx"],
                "criterion": row["criterion"], "entity": entity,
                "declared": value, "actual": statement["sentence"][:160],
                "source": "markdown",
            })
    return findings


def _neighbour_outputs(cells: list, idx: int, window: int) -> list[tuple[int, str]]:
    """Sorties des cellules de code voisines : au plus window avant ET apres."""
    neighbours: list[tuple[int, str]] = []
    for direction in (-1, 1):
        found = 0
        j = idx + direction
        while 0 <= j < len(cells) and found < window:
            cell = cells[j]
            if isinstance(cell, dict) and cell.get("cell_type") == "code":
                text = _output_text(cell.get("outputs") or [])
                if text:
                    neighbours.append((j, text))
                found += 1
            j += direction
    return neighbours


def _error_result(message: str) -> dict:
    """Resultat d'erreur commun aux entrees invalides (jamais un constat)."""
    return {
        "verdict": "ERROR", "errors": [message], "claims_scanned": 0,
        "quantifier_claims_scanned": 0, "markdown_rows_scanned": 0,
        "findings": [],
    }


def check_notebook(nb: dict, window: int = WINDOW) -> dict:
    """Scanne un carnet (structure deja lue). Rend un dict serialisable :
    verdict, affirmations parcourues, constats de contradiction.

    Trois classes de constats : etiquettes de vainqueur (tranche 1),
    quantificateurs de prose (tranche 2) et contradictions
    markdown-contre-markdown (tranche 2, cas SL-01).
    """
    if window < 1:
        return _error_result("window must be a positive integer")
    cells = nb.get("cells") or []
    if not isinstance(cells, list):
        return _error_result("cells must be a list")
    findings: list[dict] = []
    claims_scanned = 0
    quantifier_claims_scanned = 0
    comparison_rows: list[dict] = []
    shared_statements: list[dict] = []
    for idx, cell in enumerate(cells):
        if not isinstance(cell, dict) or cell.get("cell_type") != "markdown":
            continue
        src = cell.get("source", "")
        if isinstance(src, list):
            src = "".join(str(part) for part in src)
        if not isinstance(src, str) or not src.strip():
            continue
        claims = extract_winner_claims(src, idx)
        if claims:
            claims_scanned += len(claims)
            prev_code_idxs: list[int] = []
            for j in range(idx - 1, -1, -1):
                cell_j = cells[j]
                if isinstance(cell_j, dict) and cell_j.get("cell_type") == "code":
                    prev_code_idxs.append(j)
                    if len(prev_code_idxs) >= window:
                        break
            evidence: list[dict] = []
            for j in prev_code_idxs:
                text = _output_text(cells[j].get("outputs") or [])
                if text:
                    evidence.extend(extract_evidence(text, j))
            findings.extend(compare_claims(claims, evidence))
        qclaims = extract_quantifier_claims(src, idx)
        if qclaims:
            quantifier_claims_scanned += len(qclaims)
            evidence = []
            for j, text in _neighbour_outputs(cells, idx, window):
                evidence.extend(extract_outcome_evidence(text, j))
            findings.extend(compare_quantifier_claims(qclaims, evidence))
        comparison_rows.extend(extract_comparison_rows(src, idx))
        shared_statements.extend(extract_shared_statements(src, idx))
    findings.extend(compare_markdown_cells(comparison_rows, shared_statements))
    return {
        "verdict": "CONTRADICTION_DETECTED" if findings else "CLEAN",
        "claims_scanned": claims_scanned + quantifier_claims_scanned,
        "quantifier_claims_scanned": quantifier_claims_scanned,
        "markdown_rows_scanned": len(comparison_rows),
        "findings": findings,
    }