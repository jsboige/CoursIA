"""Format de trace durable et verification de derivation (Sudoku, #27214 SG1).

Le format de trace de ``inference_trace`` (``Step`` / ``Trace``) nomme une
regle et sa conclusion, mais ne conserve pas l'etat des candidats et ne se
relit pas : ``verify_trace`` ne controle que la conclusion contre la solution
unique, si bien qu'une elimination vraie mais qu'aucune regle n'a produite
passe la verification.

Un document de trace, au sens de ce module, est un objet durable (JSON,
versionne) qui porte, pour chaque etape, l'etat AVANT (grille et candidats),
l'etat APRES et la regle nommee. Il est verifiable comme DERIVATION :

  1. schema : format, version, grille, ordre de regles, statut terminal ;
  2. continuite : la grille et les candidats d'une etape a l'autre sont ceux
     que l'etape precedente laisse derriere elle ;
  3. fidelite : la regle nommee, rejouee sur l'etat declare, produit
     exactement les placements et eliminations declares ;
  4. revendication terminale : ``solved`` implique une grille pleine,
     ``stalled`` implique qu'aucune regle de l'ordre ne tire sur l'etat final ;
  5. soundness : deleguee a ``verify_trace`` (solution unique, oracle dlx).

Le module agrege aussi des documents VERIFIES en couverture par regle et par
strate (``coverage_report``) : un document refuse par la verification ne
compte aucun pas, et les grilles non resolues sont nommees. C'est la forme
auditable du fait etabli par ``rule_class_coverage`` (#27533) : le chiffre de
couverture cesse d'etre un nombre rapporte, chaque pas compte par un document
qu'un tiers peut rejouer. Le rapport enumere le corpus entier : chaque
document y figure une fois, accepte ou refuse. Un corpus refuse en entier rend
quand meme son rapport, ou tout est nomme et rien n'est compte.

Le generateur (``to_document``) applique les effets DECLARES pour construire
les etats ; le verificateur re-derive par la REGLE. Les deux chemins sont
independants : sans cela la verification serait tautologique.

Usage :
    from trace_document import to_document, verify_document
    doc = to_document(InferenceSolver(puzzle).solve())
    verdict = verify_document(doc)

    python trace_document.py --verify trace.json    # exit 0 accepte, 1 rejete
    python trace_document.py --coverage corpus.json # exit 0 tous acceptes
    python trace_document.py --render corpus.json   # meme compte, tableau markdown
"""
from __future__ import annotations

import hashlib
import json
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Set, Tuple

# Le module s'appelle aussi en CLI : l'oracle vit a la racine de la serie.
_SCRIPTS = Path(__file__).resolve().parent
_SUDOKU = _SCRIPTS.parent
for _p in (str(_SUDOKU), str(_SCRIPTS)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from inference_trace import (  # noqa: E402
    InferenceSolver,
    Step,
    Trace,
    grid_to_string,
    parse_grid,
    verify_trace,
)

FORMAT = "coursia.sudoku.trace"
VERSION = 1

STATUS_SOLVED = "solved"
STATUS_STALLED = "stalled"

STEP_KEYS = ("index", "rule", "premises", "placements", "eliminations",
             "grid_before", "candidates_before", "grid_after")

Cell = Tuple[int, int]
Triplet = Tuple[int, int, int]


# ---------------------------------------------------------------------------
# Etat : instantanes de candidats (JSON : 9 x 9 listes triees)
# ---------------------------------------------------------------------------


def candidates_snapshot(cands: List[List[Set[int]]]) -> List[List[List[int]]]:
    """Instantane JSON-safe des candidats : grille 9 x 9 de listes triees."""
    return [[sorted(cands[r][c]) for c in range(9)] for r in range(9)]


def candidates_from_snapshot(snapshot: List[List[List[int]]]) -> List[List[Set[int]]]:
    """Reconstruit les candidats depuis l'instantane du document."""
    return [[set(snapshot[r][c]) for c in range(9)] for r in range(9)]


def _grid_from_state(solver: InferenceSolver) -> str:
    return grid_to_string(solver.grid)


def _apply_step(solver: InferenceSolver, placements: Sequence[Triplet],
                eliminations: Sequence[Triplet]) -> None:
    """Applique les effets DECLARES d'une etape, en verifiant qu'ils sont possibles.

    Le placement passe par ``InferenceSolver._place`` pour ne pas recopier la
    propagation aux pairs : le generateur ne reimplemente aucune regle, il
    applique ce que l'etape declare. Une elimination deja retiree par un
    placement du meme pas est licite ; toute autre elimination d'un candidat
    absent est refusee (elle ne serait pas un effet de l'etat declare).
    """
    implied: Set[Triplet] = set()
    for (r, c, v) in placements:
        if not (0 <= r < 9 and 0 <= c < 9 and 1 <= v <= 9):
            raise ValueError(f"placement hors bornes : ({r},{c})={v}")
        if solver.grid[r][c] != 0:
            raise ValueError(f"placement sur une case deja remplie : ({r},{c})")
        if v not in solver.cands[r][c]:
            raise ValueError(
                f"placement de {v} en ({r},{c}) alors que {v} n'y est pas candidat")
        implied.update(solver._place(r, c, v))
    for (r, c, v) in eliminations:
        if not (0 <= r < 9 and 0 <= c < 9 and 1 <= v <= 9):
            raise ValueError(f"elimination hors bornes : ({r},{c})={v}")
        if (r, c, v) in implied:
            continue
        if solver.grid[r][c] != 0:
            raise ValueError(
                f"elimination en ({r},{c}) sur une case remplie")
        if v not in solver.cands[r][c]:
            raise ValueError(
                f"elimination de {v} en ({r},{c}) alors que {v} n'y est pas candidat")
        solver.cands[r][c].discard(v)


# ---------------------------------------------------------------------------
# Schema
# ---------------------------------------------------------------------------


def _check_grid(value: object, label: str) -> None:
    if not isinstance(value, str) or len(value) != 81:
        raise ValueError(f"document: {label} doit etre une chaine de 81 caracteres")
    if any(ch not in "0123456789" for ch in value):
        raise ValueError(f"document: {label} doit ne contenir que des chiffres")


def _check_triplets(value: object, label: str) -> None:
    if not isinstance(value, list):
        raise ValueError(f"document: {label} doit etre une liste")
    for item in value:
        if (not isinstance(item, list) or len(item) != 3
                or any(not isinstance(x, int) for x in item)):
            raise ValueError(f"document: {label} doit contenir des triplets [r, c, v]")
        r, c, v = item
        if not (0 <= r < 9 and 0 <= c < 9 and 1 <= v <= 9):
            raise ValueError(f"document: {label} hors bornes : {item}")


def _check_candidates(value: object, label: str) -> None:
    if (not isinstance(value, list) or len(value) != 9
            or any(not isinstance(row, list) or len(row) != 9 for row in value)):
        raise ValueError(f"document: {label} doit etre une grille 9 x 9")
    for row in value:
        for cell in row:
            if not isinstance(cell, list):
                raise ValueError(f"document: {label} : chaque case doit etre une liste")
            if any(not isinstance(v, int) or not 1 <= v <= 9 for v in cell):
                raise ValueError(f"document: {label} : candidats attendus dans 1..9")
            if cell != sorted(set(cell)):
                raise ValueError(
                    f"document: {label} : candidats tries et sans doublon attendus")


def check_schema(doc: object) -> None:
    """Valide le schema du document ; leve ``ValueError`` avec la raison."""
    if not isinstance(doc, dict):
        raise ValueError("document: objet JSON attendu")
    for key in ("format", "version", "puzzle", "rule_order", "status", "steps"):
        if key not in doc:
            raise ValueError(f"document: cle manquante '{key}'")
    if doc["format"] != FORMAT:
        raise ValueError(
            f"document: format inconnu {doc['format']!r} (attendu {FORMAT!r})")
    if doc["version"] != VERSION:
        raise ValueError(
            f"document: version {doc['version']!r} non supportee (attendu {VERSION})")
    _check_grid(doc["puzzle"], "puzzle")

    order = doc["rule_order"]
    if (not isinstance(order, list) or not order
            or any(not isinstance(r, str) for r in order)):
        raise ValueError("document: rule_order doit etre une liste non vide de noms")
    known = set(InferenceSolver.RULE_ORDER)
    unknown = sorted({r for r in order if r not in known})
    if unknown:
        raise ValueError(f"document: regles inconnues dans rule_order : {unknown}")
    if len(set(order)) != len(order):
        raise ValueError("document: rule_order contient des doublons")

    if doc["status"] not in (STATUS_SOLVED, STATUS_STALLED):
        raise ValueError(
            f"document: status {doc['status']!r} inconnu "
            f"(attendu {STATUS_SOLVED!r} ou {STATUS_STALLED!r})")

    steps = doc["steps"]
    if not isinstance(steps, list):
        raise ValueError("document: steps doit etre une liste")
    for pos, item in enumerate(steps):
        if not isinstance(item, dict):
            raise ValueError(f"document: etape {pos} doit etre un objet")
        for key in STEP_KEYS:
            if key not in item:
                raise ValueError(f"document: etape {pos}, cle manquante '{key}'")
        if item["index"] != pos:
            raise ValueError(
                f"document: etape {pos} porte index={item['index']!r}")
        if not isinstance(item["rule"], str) or item["rule"] not in known:
            raise ValueError(f"document: etape {pos}, regle inconnue {item['rule']!r}")
        if not isinstance(item["premises"], str):
            raise ValueError(f"document: etape {pos}, premises doit etre une chaine")
        _check_triplets(item["placements"], f"etape {pos}, placements")
        _check_triplets(item["eliminations"], f"etape {pos}, eliminations")
        _check_grid(item["grid_before"], f"etape {pos}, grid_before")
        _check_grid(item["grid_after"], f"etape {pos}, grid_after")
        _check_candidates(item["candidates_before"], f"etape {pos}, candidates_before")


# ---------------------------------------------------------------------------
# Generation : Trace -> document
# ---------------------------------------------------------------------------


def to_document(trace: Trace,
                rule_order: Optional[Sequence[str]] = None) -> Dict:
    """Construit le document durable d'une trace terminale.

    ``trace`` doit revendiquer un etat terminal (``solved`` ou ``stalled``) :
    une trace tronquee par ``max_steps`` ne s'emet pas, puisque le document
    porte une revendication verifiable. ``rule_order`` est l'ordre de regles
    qui a produit la trace (``RULE_ORDER`` par defaut) et devient l'ordre de
    reference de la revendication ``stalled``.

    Leve ``ValueError`` si une etape declare un effet impossible sur l'etat
    courant, ou si le statut ne correspond pas a la grille finale.
    """
    if trace.solved and trace.stalled:
        raise ValueError("trace: solved et stalled sont incompatibles")
    if not trace.solved and not trace.stalled:
        raise ValueError(
            "trace non terminale : un document porte une revendication "
            "terminale (solved ou stalled), pas une trace tronquee")
    order = list(rule_order) if rule_order is not None else list(InferenceSolver.RULE_ORDER)

    solver = InferenceSolver(trace.puzzle)
    steps: List[Dict] = []
    for position, step in enumerate(trace.steps):
        grid_before = _grid_from_state(solver)
        candidates_before = candidates_snapshot(solver.cands)
        _apply_step(solver, step.placements, step.eliminations)
        grid_after = _grid_from_state(solver)
        if step.grid_after and step.grid_after != grid_after:
            raise ValueError(
                f"etape {position} : grid_after declare ({step.grid_after}) "
                f"differe de l'etat recalcule ({grid_after})")
        steps.append({
            "index": position,
            "rule": step.rule,
            "premises": step.premises,
            "placements": [list(p) for p in step.placements],
            "eliminations": [list(e) for e in step.eliminations],
            "grid_before": grid_before,
            "candidates_before": candidates_before,
            "grid_after": grid_after,
        })

    final_grid = _grid_from_state(solver)
    if trace.solved and "0" in final_grid:
        raise ValueError("trace marquee solved mais la grille finale est incomplete")
    if trace.stalled and "0" not in final_grid:
        raise ValueError("trace marquee stalled mais la grille finale est complete")

    return {
        "format": FORMAT,
        "version": VERSION,
        "puzzle": solver.puzzle,
        "rule_order": order,
        "status": STATUS_SOLVED if trace.solved else STATUS_STALLED,
        "steps": steps,
    }


def from_document(doc: Dict) -> Trace:
    """Reconstruit une ``Trace`` depuis un document valide (schema verifie)."""
    check_schema(doc)
    trace = Trace(puzzle=doc["puzzle"],
                  solved=doc["status"] == STATUS_SOLVED,
                  stalled=doc["status"] == STATUS_STALLED)
    for item in doc["steps"]:
        trace.steps.append(Step(
            index=item["index"],
            rule=item["rule"],
            premises=item["premises"],
            placements=[tuple(p) for p in item["placements"]],
            eliminations=[tuple(e) for e in item["eliminations"]],
            grid_after=item["grid_after"],
        ))
    return trace


# ---------------------------------------------------------------------------
# Verification du document
# ---------------------------------------------------------------------------


@dataclass
class DocumentVerdict:
    """Verdict de verification d'un document de trace."""

    accepted: bool
    n_steps: int = 0
    schema_ok: bool = True
    continuity_ok: bool = True
    fidelity_ok: bool = True
    terminal_ok: bool = True
    oracle_ok: bool = True
    reasons: List[str] = field(default_factory=list)

    @property
    def n_bad(self) -> int:
        return sum(1 for ok in (self.schema_ok, self.continuity_ok,
                                self.fidelity_ok, self.terminal_ok,
                                self.oracle_ok) if not ok)


def _walk(doc: Dict) -> Tuple[bool, List[str], Optional[InferenceSolver]]:
    """Rejoue les effets declares ; rend la continuite et l'etat final."""
    reasons: List[str] = []
    solver = InferenceSolver(doc["puzzle"])
    for item in doc["steps"]:
        pos = item["index"]
        if item["grid_before"] != _grid_from_state(solver):
            reasons.append(
                f"continuite etape {pos} : grid_before declare "
                f"({item['grid_before']}) differe de l'etat courant "
                f"({_grid_from_state(solver)})")
            return False, reasons, None
        if item["candidates_before"] != candidates_snapshot(solver.cands):
            reasons.append(
                f"continuite etape {pos} : candidates_before declare differe "
                "des candidats de l'etat courant")
            return False, reasons, None
        try:
            _apply_step(solver,
                        [tuple(p) for p in item["placements"]],
                        [tuple(e) for e in item["eliminations"]])
        except ValueError as exc:
            reasons.append(f"continuite etape {pos} : {exc}")
            return False, reasons, None
        if item["grid_after"] != _grid_from_state(solver):
            reasons.append(
                f"continuite etape {pos} : grid_after declare "
                f"({item['grid_after']}) differe de l'etat obtenu "
                f"({_grid_from_state(solver)})")
            return False, reasons, None
    return True, reasons, solver


def _replay_step(puzzle: str, item: Dict) -> Optional[Step]:
    """Rejoue la regle nommee sur l'etat declare de l'etape."""
    replay = InferenceSolver(item["grid_before"])
    # ``_is_given`` (rectangles) doit voir la grille d'origine, pas l'etat courant
    replay.puzzle = puzzle
    replay.cands = candidates_from_snapshot(item["candidates_before"])
    trace = replay.solve(rules=[item["rule"]], max_steps=1)
    return trace.steps[0] if trace.steps else None


def _check_fidelity(doc: Dict) -> Tuple[bool, List[str]]:
    reasons: List[str] = []
    for item in doc["steps"]:
        pos = item["index"]
        declared_p = sorted(tuple(p) for p in item["placements"])
        declared_e = sorted(tuple(e) for e in item["eliminations"])
        produced = _replay_step(doc["puzzle"], item)
        if produced is None:
            reasons.append(
                f"fidelite etape {pos} : la regle '{item['rule']}' ne tire pas "
                "sur l'etat declare")
            return False, reasons
        got_p = sorted(produced.placements)
        got_e = sorted(produced.eliminations)
        if got_p != declared_p or got_e != declared_e:
            reasons.append(
                f"fidelite etape {pos} : la regle '{item['rule']}' produit "
                f"placements={got_p} eliminations={got_e}, le document declare "
                f"placements={declared_p} eliminations={declared_e}")
            return False, reasons
    return True, reasons


def _check_terminal(doc: Dict,
                    final: Optional[InferenceSolver]) -> Tuple[bool, List[str]]:
    reasons: List[str] = []
    if doc["status"] == STATUS_SOLVED:
        final_grid = (doc["steps"][-1]["grid_after"] if doc["steps"]
                      else grid_to_string(parse_grid(doc["puzzle"])))
        if "0" in final_grid:
            reasons.append(
                "revendication solved : la grille finale porte encore des cases vides")
            return False, reasons
        return True, reasons

    if final is None:
        # La marche a deja echoue ; son motif suffit.
        return True, reasons
    final_grid = _grid_from_state(final)
    if "0" not in final_grid:
        reasons.append(
            "revendication stalled : la grille finale est complete, "
            "l'inference pure a donc resolu le puzzle")
        return False, reasons
    probe = InferenceSolver(final_grid)
    probe.puzzle = doc["puzzle"]
    probe.cands = [[set(cell) for cell in row] for row in final.cands]
    res = probe.solve(rules=doc["rule_order"], max_steps=1)
    if res.steps:
        reasons.append(
            f"revendication stalled : la regle '{res.steps[0].rule}' tire encore "
            "sur l'etat final")
        return False, reasons
    return True, reasons


def verify_document(doc: Dict) -> DocumentVerdict:
    """Verifie un document de trace comme derivation complete."""
    try:
        check_schema(doc)
    except ValueError as exc:
        return DocumentVerdict(False, schema_ok=False, reasons=[str(exc)])

    n_steps = len(doc["steps"])
    continuity_ok, reasons, final = _walk(doc)
    fidelity_ok, fidelity_reasons = _check_fidelity(doc)
    terminal_ok, terminal_reasons = _check_terminal(doc, final)

    oracle_ok = True
    oracle_reason = ""
    oracle = verify_trace(from_document(doc))
    if not oracle.accepted:
        oracle_ok = False
        bad = next((v for v in oracle.step_verdicts if not v.ok), None)
        if bad is not None:
            oracle_reason = f"soundness etape {bad.index} ({bad.rule}) : {bad.reason}"
        else:
            oracle_reason = f"soundness : {oracle.reason}"

    all_reasons = list(reasons) + list(fidelity_reasons) + list(terminal_reasons)
    if oracle_reason:
        all_reasons.insert(0, oracle_reason)
    accepted = (continuity_ok and fidelity_ok and terminal_ok and oracle_ok)
    return DocumentVerdict(
        accepted=accepted,
        n_steps=n_steps,
        schema_ok=True,
        continuity_ok=continuity_ok,
        fidelity_ok=fidelity_ok,
        terminal_ok=terminal_ok,
        oracle_ok=oracle_ok,
        reasons=all_reasons,
    )


# ---------------------------------------------------------------------------
# Couverture auditable : documents verifies -> comptes par regle et par strate
# ---------------------------------------------------------------------------

COVERAGE_FORMAT = "coursia.sudoku.coverage"
COVERAGE_VERSION = 1


@dataclass
class CoverageEntry:
    """Une grille du corpus : sa strate, son document, et le verdict qui l'accompagne."""

    stratum: str
    document: Dict
    verdict: DocumentVerdict
    rules_used: Dict[str, int] = field(default_factory=dict)

    @property
    def accepted(self) -> bool:
        return self.verdict.accepted

    @property
    def puzzle(self) -> str:
        value = self.document.get("puzzle")
        return value if isinstance(value, str) else ""

    @property
    def label(self) -> str:
        """Ce qui nomme la grille dans un tableau court (``puzzle_label``)."""
        return puzzle_label(self.puzzle)

    @property
    def status(self) -> str:
        value = self.document.get("status")
        return value if isinstance(value, str) else ""


def puzzle_label(puzzle: str) -> str:
    """Les neuf premiers caracteres d'une grille, ou une mention si elle est absente.

    Un document refuse au schema peut ne porter aucune grille : le tableau le
    nomme alors par cette mention plutot que par un prefixe vide.
    """
    return f"{puzzle[:9]}..." if puzzle else "<sans puzzle>"


def coverage_entry(stratum: str, doc: Dict) -> CoverageEntry:
    """Verifie un document et ne compte ses pas que s'il est accepte.

    Un document refuse garde ``rules_used`` vide : la couverture ne s'appuie
    jamais sur une derivation non verifiee, et le refus reste nomme dans le
    rapport au lieu de disparaitre du total.
    """
    if not isinstance(stratum, str) or not stratum:
        raise ValueError("couverture : chaque entree porte une strate nommee")
    verdict = verify_document(doc)
    used: Dict[str, int] = {}
    if verdict.accepted:
        for item in doc["steps"]:
            used[item["rule"]] = used.get(item["rule"], 0) + 1
    return CoverageEntry(stratum=stratum, document=doc, verdict=verdict,
                         rules_used=used)


def coverage_report(entries: Sequence[CoverageEntry],
                    rule_order: Optional[Sequence[str]] = None,
                    source_sha256: Optional[str] = None) -> Dict:
    """Agrege des documents verifies en comptes par regle et par strate.

    ``rule_order`` est l'ordre de reference ; absent, celui que declare le
    premier document accepte. Les documents acceptes doivent declarer le MEME
    ordre : deux ordres melanges rendraient ``rules_never_fired`` ambigu, donc
    la mesure echoue plutot que de choisir un camp. Une etape nommant une regle
    hors de l'ordre de reference echoue de meme : aucun pas n'est omis en
    silence. L'echec est reserve a ces deux cas, et ils supposent un document
    ACCEPTE : l'ordre d'un document refuse ne pese pas. Un corpus refuse en
    entier rend donc son rapport, vide de comptes et non de noms.

    Sortie JSON-safe : ``totals``, ``by_stratum``, ``by_rule`` par strate,
    ``rules_never_fired`` (regles de l'ordre qui ne tirent dans aucun document
    accepte), ``residual`` (grilles acceptees non resolues), ``refused``
    (documents rejetes avec leurs motifs) et ``accepted_documents``. Ces deux
    dernieres listes enumerent le corpus entier : chaque document y figure une
    fois, a sa ``position`` dans ``entries``. ``source_sha256`` est
    l'empreinte du fichier d'entree quand le rapport vient du CLI, ``None``
    quand la fonction recoit des entrees deja chargees.
    """
    order = list(rule_order) if rule_order is not None else None
    if order is None:
        for entry in entries:
            declared = entry.document.get("rule_order")
            if entry.accepted and isinstance(declared, list) and declared:
                order = list(declared)
                break
    if order is None:
        if any(entry.accepted for entry in entries):
            raise ValueError(
                "couverture : aucun document accepte ne declare rule_order")
        order = []

    for entry in entries:
        if not entry.accepted:
            continue
        declared = entry.document.get("rule_order")
        if not isinstance(declared, list) or declared != order:
            raise ValueError(
                f"couverture : rule_order melange a la grille "
                f"{entry.label} ({len(declared) if isinstance(declared, list) else 0} "
                f"regles declarees, {len(order)} attendues dans le meme ordre)")

    strata = sorted({entry.stratum for entry in entries})
    by_stratum = {name: {"documents": 0, "accepted": 0, "refused": 0,
                         "solved": 0, "stalled": 0, "steps": 0}
                  for name in strata}
    by_rule = {rule: {name: 0 for name in strata} for rule in order}
    refused: List[Dict] = []
    accepted: List[Dict] = []
    residual: List[Dict] = []
    totals = {"documents": len(entries), "accepted": 0, "refused": 0,
              "solved": 0, "stalled": 0, "steps": 0}

    def named(position: int, entry: CoverageEntry) -> Dict:
        return {"position": position, "stratum": entry.stratum,
                "puzzle": entry.puzzle}

    for position, entry in enumerate(entries):
        cell = by_stratum[entry.stratum]
        cell["documents"] += 1
        if not entry.accepted:
            cell["refused"] += 1
            totals["refused"] += 1
            refused.append({**named(position, entry),
                            "reasons": list(entry.verdict.reasons)})
            continue
        cell["accepted"] += 1
        totals["accepted"] += 1
        cell["steps"] += entry.verdict.n_steps
        totals["steps"] += entry.verdict.n_steps
        counted = {**named(position, entry), "steps": entry.verdict.n_steps}
        accepted.append(counted)
        if entry.status == STATUS_SOLVED:
            cell["solved"] += 1
            totals["solved"] += 1
        else:
            cell["stalled"] += 1
            totals["stalled"] += 1
            residual.append(counted)
        for rule, count in entry.rules_used.items():
            if rule not in by_rule:
                raise ValueError(
                    f"couverture : l'etape d'une grille nomme la regle "
                    f"'{rule}', absente de l'ordre de reference")
            by_rule[rule][entry.stratum] += count

    never_fired = [rule for rule in order if sum(by_rule[rule].values()) == 0]

    def by_name(row: Dict) -> Tuple[str, str, int]:
        return (row["stratum"], row["puzzle"], row["position"])

    return {
        "format": COVERAGE_FORMAT,
        "version": COVERAGE_VERSION,
        "rule_order": order,
        "strata": strata,
        "totals": totals,
        "by_stratum": by_stratum,
        "by_rule": by_rule,
        "rules_never_fired": never_fired,
        "residual": sorted(residual, key=by_name),
        "accepted_documents": sorted(accepted, key=by_name),
        "refused": refused,
        "source_sha256": source_sha256,
    }


def render_coverage(result: Dict) -> str:
    """Tableau markdown : regles en lignes, strates en colonnes, total a droite."""
    strata = list(result["strata"])
    lines = ["| Regle | " + " | ".join(strata) + " | Total |",
             "|---|" + "---:|" * (len(strata) + 1)]
    for rule in result["rule_order"]:
        cells = [str(result["by_rule"][rule][name]) for name in strata]
        total = sum(result["by_rule"][rule].values())
        lines.append(f"| `{rule}` | " + " | ".join(cells) + f" | {total} |")
    totals = result["totals"]
    lines.append("")
    lines.append(f"Documents : {totals['documents']} ; acceptes "
                 f"{totals['accepted']} ; refuses {totals['refused']} ; "
                 f"resolues {totals['solved']} ; residuelles "
                 f"{totals['stalled']} ; {totals['steps']} pas comptes.")
    lines.append("Un compte dit combien de fois une règle est la première "
                 "applicable dans `RULE_ORDER`, pas combien de fois elle "
                 "s'appliquait : une règle placée après une règle plus "
                 "générale peut rester à zéro sans être inutile sur ces "
                 "corpus.")
    if result["rules_never_fired"]:
        lines.append("Règles qui ne tirent dans aucun document accepté : "
                     + ", ".join(f"`{r}`" for r in result["rules_never_fired"]))
    if result["refused"]:
        lines.append("Documents refuses (non comptes) : "
                     + ", ".join(f"{r['stratum']}/{puzzle_label(r['puzzle'])}"
                                 for r in result["refused"]))
    if result.get("source_sha256"):
        lines.append(f"Source : sha256 {result['source_sha256']}.")
    return "\n".join(lines)


# ---------------------------------------------------------------------------
# CLI : verifier un document depuis un fichier
# ---------------------------------------------------------------------------


def _load_coverage_entries(path: str) -> Tuple[List[CoverageEntry], str]:
    """Charge un corpus de documents : liste d'objets ``{stratum, document}``.

    Le fichier porte soit la liste nue, soit ``{"entries": [...]}``. Chaque
    entree est verifiee a l'instant du chargement, pas au moment du compte.
    Rend les entrees et l'empreinte ``sha256`` des octets du fichier : le
    rapport la garde, pour qu'un tiers sache quel corpus il lit.
    """
    with open(path, "rb") as handle:
        raw = handle.read()
    payload = json.loads(raw.decode("utf-8"))
    items = payload.get("entries") if isinstance(payload, dict) else payload
    if not isinstance(items, list) or not items:
        raise ValueError("couverture : liste non vide d'entrees attendue")
    entries: List[CoverageEntry] = []
    for pos, item in enumerate(items):
        if (not isinstance(item, dict) or "stratum" not in item
                or "document" not in item):
            raise ValueError(
                f"couverture : entree {pos} doit porter stratum et document")
        entries.append(coverage_entry(item["stratum"], item["document"]))
    return entries, hashlib.sha256(raw).hexdigest()


def main(argv: Sequence[str]) -> int:
    if len(argv) == 2 and argv[0] == "--verify":
        with open(argv[1], encoding="utf-8") as handle:
            doc = json.load(handle)
        verdict = verify_document(doc)
        if verdict.accepted:
            print(f"ACCEPTE : {verdict.n_steps} etapes verifiees")
            return 0
        print(f"REJETE ({verdict.n_bad} controle(s) en echec, "
              f"{verdict.n_steps} etapes)")
        for reason in verdict.reasons:
            print(f"  - {reason}")
        return 1
    if len(argv) == 2 and argv[0] in ("--coverage", "--render"):
        entries, source_sha256 = _load_coverage_entries(argv[1])
        result = coverage_report(entries, source_sha256=source_sha256)
        if argv[0] == "--render":
            print(render_coverage(result))
        else:
            print(json.dumps(result, indent=1, ensure_ascii=False))
        return 1 if result["refused"] else 0
    print("usage: python trace_document.py --verify <document.json>\n"
          "       python trace_document.py --coverage <corpus.json>\n"
          "       python trace_document.py --render <corpus.json>",
          file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
