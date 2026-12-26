#!/usr/bin/env python3
"""G7 de la grille d'audit pedagogique (#31402) : numerotation des exercices.

Question G7 de la grille (issue #31402, fille #32488) :

    « La numerotation des exercices est-elle continue (repart a 1, pas de
    trou) et un exemple guide precede-t-il chaque exercice du meme concept ? »

Cette question n'etait portee par AUCUN organe : ``count_exercises.py`` compte
les exercices (seuil de 3), ``check_pr_exercises.py`` le rend visible sur une
PR, mais aucun ne regarde la CONTINUITE de la numerotation ni l'ordre
« exemple guide avant exercice ». Les deux defauts constates par le
mainteneur sur Search-02 (numerotation 1, 3, 4, 5 ; exemples guides places
apres les exercices) ne pouvaient donc etre ni detectes ni comptes.

Le script consomme, il ne reimplemente pas :

* ``count_exercises.count_exercises_in_notebook`` -- le COMPTE des exercices
  (et le seuil de 3) ; c'est lui qui consomme deja la convention
  d'attribution des exemples guides credites (``check_credited_examples``),
  que cet organe ne reimplemente pas ;
* ``exercises_count_decision.exercise_number`` -- le numero d'exercice ;
  ``exercises_count_decision.section_header`` -- le titre qui regit une
  cellule ;
* ``count_exercises.classify_notebook`` -- le genre du carnet (setup, Lean,
  artefact : hors corpus pedagogique).

La NUMEROTATION, elle, se lit au niveau du LECTEUR : un carnet
n'IDENTIFIE ses exercices que par ce qui les NOMME -- un titre markdown
(« ## Exercice 2 -- ... ») ou le premier commentaire d'une cellule de code
(« # Exercice 2 : ... »). Le compteur canonique, lui, detecte des STUBS :
il compte une section « ## 6. Exercices » TROIS fois (mesure : RL-06-DQN,
cellules 31, 31, 31) et rate les exercices enchaines dans les commentaires
de code (RL-06-DQN, cellules 32, 33, 34 ; Causalite-01, cellules 40, 41,
42). Sa liste de hits n'est donc pas une SUITE de numeros exploitable :
l'organe lit les ENONCES que le lecteur voit et garde le compteur
canonique pour le compte.

Trois regles sont produites, avec une echelle de severite qui ne declares
ERROR que ce qui est OBJECTIF :

``G7-a`` -- CONTINUITE de la numerotation, lue dans l'ordre du carnet.
Deux cas distincts, deux severites :

* un TROU au milieu de la suite (l'exercice 1 suivi de l'exercice 3) est
  un ERROR : un nombre saute entre deux exercices presents, le lecteur
  ne peut pas le reconstruire ;
* une suite qui COMMENCE a N > 1 est un ADVISORY : c'est legitime dans
  une serie qui poursuit la numerotation d'un carnet precedent (mesure :
  71 carnets du corpus, dont 20 portent un marqueur de continuation
  dans leur introduction) ;
* un numero DECLARE deux fois dans le meme concept est un ERROR : deux
  TITRES de meme numero ne se fusionnent jamais (mesure : PT-11d, cellule
  36 ; QC-Py-05, cellules 11, 29 et 42 ; QC-Py-07, cellules 32, 55 et 68 ;
  MGS-07b, cellules 10 et 13 -- quatre carnets, huit ERROR).

Trois apparences de doublon ne sont PAS un doublon, et l'organe les ecarte :

* un titre qui RENVOIE a l'exercice enonce plus bas (« Exercice 2 (place
  plus bas dans cette Partie 4) ») ne declare rien : il pointe (mesure :
  QC-Py-22, cellules 33 et 34) ;
* un « Exemple guide N » porte le numero de l'exercice qu'il digere : la
  convention de labelling garde le numero d'origine, donc le numero est
  PRESENT mais CONSOMME (mesure : SL-01, ou les numeros 3 et 5 n'existent
  que comme exemples guides) ;
* deux CELLULES DE CODE de meme numero sont un seul exercice : une cellule
  de code n'est pas une DECLARATION, c'est une implementation -- le stub
  et la « demonstration attendue » qui suit portent le meme numero
  (mesure : Argumentation-02b, cellules 16-17 et 19-20).

``G7-b`` (ADVISORY) -- EXEMPLE AVANT EXERCICE : le premier exercice du carnet
doit etre precede d'un exemple guide. C'est l'ordre qui compte (les exemples
placés APRES les exercices ne servent plus l'etudiant), et c'est la partie
decidable de la question G7.

``G7-c`` (ADVISORY) -- CONTRADICTION entre un stub et son en-tete : le
commentaire du stub annonce un exercice que l'en-tete qui le regit ne
declare pas (mesure : GameTheory-03e, en-tete « Exercice 4 » suivi du
stub « # Exercice 1 -- le mur du pas »). C'est un ADVISORY et non un
ERROR : le commentaire peut legitimer desiguer un autre exercice (mesure :
GameTheory-06, cellule 76, un espace de travail qui cite l'exercice 1
lointain), et l'organe ne tranche pas ce jugement-la. Une cellule d'en-tete
qui regroupe PLUSIEURS enonces ne contredit pas : le stub qui suit
appartient a l'un d'eux (mesure : MGS-07b, ou la section « Exercices »
enonce les trois exercices du carnet).

L'absence TOTALE d'exemple titre n'est pas un finding par carnet : la
mesure sur le corpus pedagogique (2543 carnets, 2026-12-22) montre que
1840 d'entre eux (72 %) ne titrent aucun exemple -- la convention de
labelling « Exemple guide » n'est pas appliquee dans le corpus. Le constat
est porte au niveau du corpus ; l'organe ne garde que l'ecart decidable.

MESURE finale sur le meme corpus (2543 carnets, 2026-12-22) : 8 ERROR
repartis sur 4 carnets (les quatre doublons de numerotation ci-dessus,
verifies a la main cellule par cellule) et 248 ADVISORY sur 207 carnets ;
par regle, 76 G7-a, 127 G7-b et 53 G7-c.

La partie « du MEME CONCEPT » de la question G7 n'est PAS mesuree ici : le
« concept » est un jugement pedagogique, pas une donnee du carnet. Une
notion mecanique de concept (titre de niveau 1 ou 2) a ete mesuree sur les
huit carnets de la selection de seance du pilote (#32488) : elle produisait
6 advisories, dont 4 dus au DECOUPAGE (un titre « Resume » ou « Exercices »
ouvre un groupe qui n'est pas un concept). L'organe rend donc l'ecart
DECIDABLE audible et laisse le judgement de concept a l'auditeur -- un
organe qui devine le concept produit des faux positifs.

Le carnet est lu tel quel ; l'organe ne modifie rien.

Usage :
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb --json
    python scripts/notebook_tools/check_exercise_numbering.py Dossier/ --json
    python scripts/notebook_tools/check_exercise_numbering.py NB.ipynb --check
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

_TOOLS_DIR = Path(__file__).resolve().parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from count_exercises import (  # noqa: E402
    classify_notebook,
    count_exercises_in_notebook,
)
from curriculum.exercise_numbering_statements import (  # noqa: E402
    ADVISORY,
    ERROR,
    ExerciseRecord,
    Finding,
    _exercise_statements,
    _merge_records,
    _walk_cells,
)

@dataclass
class NotebookReport:
    """Le verdict de l'organe sur UN carnet."""

    path: str
    kind: str
    exercises: int = 0
    statements: int = 0
    numbered: int = 0
    variants: list[str] = field(default_factory=list)
    examples: int = 0
    groups: int = 0
    findings: list[Finding] = field(default_factory=list)
    error: str = ""

    @property
    def errors(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == ERROR]

    @property
    def advisories(self) -> list[Finding]:
        return [f for f in self.findings if f.severity == ADVISORY]



def _base_number(number: str) -> int | None:
    """Le numero de BASE d'une numerotation (« 1b » -> 1, « 1.1 » -> None).

    Un suffixe LETTRE marque une variante du meme exercice
    (« Exercice 1b » est la suite de l'exercice 1, pas une autre serie) :
    pour la CONTINUITE, il compte comme son numero de base. Un numero
    DECIMAL (« 1.1 ») est une autre serie (mesure : QC-Py-26) et ne
    rentre pas dans la suite entiere.
    """
    if re.fullmatch(r"\d+[a-z]?", number):
        return int(re.match(r"\d+", number).group())
    return None


def _is_restart(previous_number: str | None, number: str | None) -> bool:
    """La numerotation REDESCEND-t-elle ?

    Une serie d'exercices peut recommencer a 1 au milieu d'un carnet
    (les parties d'un meme notebook renumerotent chacune leurs
    exercices). Les numeros vus avant la descente ne sont alors pas des
    doublons.
    """
    if previous_number is None or number is None:
        return False
    previous_base = _base_number(previous_number)
    current_base = _base_number(number)
    if previous_base is None or current_base is None:
        return False
    return current_base < previous_base


def _check_continuity(
    records: list[ExerciseRecord],
    explained: set[str],
    example_numbers: set[str] | None = None,
) -> list[Finding]:
    """Regle G7-a : la numerotation repart a 1 et ne saute aucun nombre.

    Un numero MANQUANT n'est un trou que s'il n'est pas DIGERE (present
    dans un exemple guide) : voir ``_explained_numbers``.

    Un numero porte par un « Exemple guide N » rend le numero PRESENT mais
    consomme : il excuse donc un TROU INTERIEUR (entre deux enonces d'un
    meme concept), le trou ENTRE concepts, et l'advisory « la numerotation
    ne repart pas a 1 » (mesure : Z3-01b, exemples guides 1, 2, 3 puis
    exercice 4 ; le lecteur voit la serie complete, les numeros manquants
    ont ete digeres en exemples). Pour le premier exercice numerote
    seulement, un numero qui apparait plus loin dans le carnet n'est
    jamais « absent » non plus (mesure : CSP-07-Soft-CSharp, exercice 4
    en cellule 34, exercice 1 en cellule 36).
    """
    consumed = explained | (example_numbers or set())
    findings: list[Finding] = []
    all_numbered = [r for r in records if r.number is not None]
    # La CONTINUITE se lit sur les numeros ENTIERS et leurs variantes
    # a suffixe lettre (« Exercice 1b » compte comme le 1) : une
    # numerotation decimale (« Exercice 1.1 », « Exercice 1.2 ») est
    # une autre serie, pas une suite manquant (mesure : QC-Py-26) ;
    # « Exercice 1b » est la variante du 1 (mesure : App-05).
    numbered = [r for r in all_numbered if _base_number(r.number) is not None]

    # Les DOUBLONS se lisent sur TOUS les numeros, decimaux compris.
    seen_in_group: dict[int, dict[str, int]] = {}
    previous_seen: ExerciseRecord | None = None
    for current in all_numbered:
        if (
            previous_seen is not None
            and current.number == previous_seen.number
            and previous_seen.cell_type != current.cell_type
            and current.cell_index - previous_seen.cell_index <= 3
        ):
            # En-tete et stub du meme exercice : une seule occurrence.
            previous_seen = current
            continue
        if previous_seen is not None and _is_restart(previous_seen.number, current.number):
            # La numerotation REDESCEND : une serie nouvelle commence, les
            # numeros deja vus ne sont plus des doublons (mesure :
            # 06-Meal_Planner, dont les parties B et C renumerotent leurs
            # exercices a partir de 1).
            seen_in_group.pop(current.group, None)
        seen = seen_in_group.setdefault(current.group, {})
        if current.number in seen:
            first_cell = seen[current.number]
            findings.append(
                Finding(
                    rule="G7-a",
                    severity=ERROR,
                    cell_index=current.cell_index,
                    message=(
                        f"numero d'exercice duplique : l'exercice "
                        f"{current.number} apparait deux fois dans le concept "
                        f"« {current.group_title} » (cellules {first_cell} et "
                        f"{current.cell_index})"
                    ),
                )
            )
        else:
            seen[current.number] = current.cell_index
        previous_seen = current

    if not numbered:
        return findings

    first = numbered[0]
    unnumbered_before = any(
        r.number is None and r.cell_index < first.cell_index for r in records
    )
    # Un numero porte par un exemple guide est present (consomme) ; un
    # numero qui apparait plus loin dans le carnet existe aussi : seul
    # reste « absent » celui qui n'existe ni en exemple ni en exercice.
    present = {str(_base_number(r.number)) for r in numbered}
    missing_before = [
        str(n)
        for n in range(1, _base_number(first.number))
        if str(n) not in consumed and str(n) not in present
    ]
    if _base_number(first.number) != 1 and not unnumbered_before and missing_before:
        findings.append(
            Finding(
                rule="G7-a",
                severity=ADVISORY,
                cell_index=first.cell_index,
                message=(
                    f"la numerotation des exercices ne repart pas a 1 "
                    f"(premier exercice numerote : {first.number}, cellule "
                    f"{first.cell_index}, groupe « {first.group_title} » ; "
                    f"numero(s) absent(s) : {', '.join(missing_before)}) -- "
                    f"legitime dans une serie qui continue la numerotation "
                    f"d'un carnet precedent"
                ),
            )
        )

    previous: ExerciseRecord | None = None
    for current in numbered:
        if (
            previous is not None
            and current.number == previous.number
            and previous.cell_type != current.cell_type
            and current.cell_index - previous.cell_index <= 3
        ):
            # En-tete et stub du meme exercice : une seule occurrence.
            continue
        if previous is not None:
            expected = _base_number(previous.number) + 1
            actual = _base_number(current.number)
            if current.group == previous.group:
                if actual != expected:
                    missing = [
                        str(n) for n in range(expected, actual)
                        if str(n) not in consumed
                    ]
                    if missing:
                        findings.append(
                            Finding(
                                rule="G7-a",
                                severity=ERROR,
                                cell_index=current.cell_index,
                                message=(
                                    f"trou de numerotation : l'exercice "
                                    f"{previous.number} est suivi de l'exercice "
                                    f"{current.number} (attendu {expected}), meme "
                                    f"concept « {current.group_title} » ; "
                                    f"numero(s) absent(s) : {', '.join(missing)} "
                                    f"(cellule {current.cell_index})"
                                ),
                            )
                        )
            elif actual not in (1, expected):
                missing = [
                    str(n) for n in range(expected, actual) if str(n) not in consumed
                ]
                if missing:
                    findings.append(
                        Finding(
                            rule="G7-a",
                            severity=ADVISORY,
                            cell_index=current.cell_index,
                            message=(
                                f"trou de numerotation entre concepts : l'exercice "
                                f"{previous.number} (« {previous.group_title} ») est "
                                f"suivi de l'exercice {current.number} "
                                f"(« {current.group_title} »), attendu {expected} ou "
                                f"un redemarrage a 1 ; numero(s) absent(s) : "
                                f"{', '.join(missing)} (cellule {current.cell_index}) "
                                f"-- depend de l'intention de l'auteur : une serie "
                                f"nouvelle peut reprendre la numerotation a son "
                                f"propre rythme"
                            ),
                        )
                    )
        previous = current
    return findings


def _check_examples(records: list[ExerciseRecord], walk: _CellWalk) -> list[Finding]:
    """Regle G7-b : un exemple guide precede-t-il le premier exercice ?

    L'absence TOTALE d'exemple titre n'est PAS un finding par carnet : la
    mesure sur le corpus pedagogique (2543 carnets, 2026-12-22) montre que
    1840 d'entre eux (72 %) ne titrent aucun exemple -- la convention de
    labelling « Exemple guide » n'est pas appliquee dans le corpus. Un
    finding par carnet sur cette mesure serait donc 1840 faux positifs : le
    constat est porte au niveau du corpus (dans le corps de la PR), et
    l'organe ne garde que l'ecart decidable -- l'ORDRE.
    """
    findings: list[Finding] = []
    if not walk.example_cells:
        return findings
    if not records:
        return findings
    numbered = [r for r in records if r.number is not None]
    first_exercise = numbered[0] if numbered else records[0]
    if not any(cell < first_exercise.cell_index for cell in walk.example_cells):
        findings.append(
            Finding(
                rule="G7-b",
                severity=ADVISORY,
                cell_index=first_exercise.cell_index,
                message=(
                    f"aucun exemple guide TITRE ne precede le premier exercice "
                    f"(exercice {first_exercise.number or 'non numerote'}, "
                    f"cellule {first_exercise.cell_index}) ; les exemples "
                    f"titres sont plus loin dans le carnet. Les solutions non "
                    f"titrees ne sont pas comptees comme exemples (la "
                    f"convention de labelling les nomme « Exemple guide »)"
                ),
            )
        )
    return findings


def analyse_notebook(path: Path) -> NotebookReport:
    """Analyse UN carnet et rend son verdict."""
    kind, _threshold = classify_notebook(path)
    report = NotebookReport(path=str(path), kind=kind)
    try:
        count = count_exercises_in_notebook(path)
        if count.parse_error:
            raise ValueError(count.parse_error)
        with open(path, "r", encoding="utf-8-sig") as handle:
            nb = json.load(handle)
        cells = nb.get("cells", [])
    except (ValueError, OSError, json.JSONDecodeError) as exc:
        report.error = str(exc)
        return report
    walk = _walk_cells(cells)
    records, explained, example_numbers, contradictions = _exercise_statements(cells)
    records = _merge_records(records)
    report.exercises = len(count.exercises)
    report.statements = len(records)
    report.numbered = sum(1 for r in records if r.number is not None)
    report.variants = [
        r.number for r in records if r.number is not None and not r.number.isdigit()
    ]
    report.examples = sum(walk.examples_in_group.values())
    report.groups = len({r.group for r in records})
    report.findings.extend(contradictions)
    report.findings.extend(_check_continuity(records, explained, example_numbers))
    report.findings.extend(_check_examples(records, walk))
    return report


def _collect_paths(inputs: list[str]) -> list[Path]:
    paths: list[Path] = []
    for raw in inputs:
        candidate = Path(raw)
        if candidate.is_dir():
            paths.extend(sorted(candidate.rglob("*.ipynb")))
        else:
            paths.append(candidate)
    return paths


def _render_text(reports: list[NotebookReport]) -> str:
    lines: list[str] = []
    for report in reports:
        lines.append(f"== {report.path} (genre : {report.kind})")
        if report.error:
            lines.append(f"   ERREUR DE LECTURE : {report.error}")
            continue
        lines.append(
            f"   exercices={report.exercises} enonces={report.statements} "
            f"numerotes={report.numbered} "
            f"exemples={report.examples} concepts={report.groups}"
        )
        if report.variants:
            lines.append(
                f"   variantes de numerotation hors sequence : "
                f"{', '.join(sorted(set(report.variants)))}"
            )
        if not report.findings:
            lines.append("   aucun ecart")
        for finding in report.findings:
            cell = (
                f"cellule {finding.cell_index}" if finding.cell_index is not None
                else "cellule -"
            )
            lines.append(
                f"   [{finding.severity}] {finding.rule} ({cell}) : "
                f"{finding.message}"
            )
    errors = sum(len(r.errors) for r in reports)
    advisories = sum(len(r.advisories) for r in reports)
    lines.append(
        f"-- {len(reports)} carnet(s) : {errors} ERROR, {advisories} ADVISORY"
    )
    return "\n".join(lines)


def _payload(reports: list[NotebookReport]) -> dict[str, Any]:
    return {
        "notebooks": [
            {
                "path": r.path,
                "kind": r.kind,
                "exercises": r.exercises,
                "statements": r.statements,
                "numbered": r.numbered,
                "examples": r.examples,
                "groups": r.groups,
                "variants": r.variants,
                "error": r.error,
                "findings": [asdict(f) for f in r.findings],
            }
            for r in reports
        ],
        "totals": {
            "notebooks": len(reports),
            "errors": sum(len(r.errors) for r in reports),
            "advisories": sum(len(r.advisories) for r in reports),
        },
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "G7 de la grille d'audit pedagogique (#31402) : continuite de la "
            "numerotation des exercices et exemple guide avant l'exercice du "
            "meme concept."
        )
    )
    parser.add_argument(
        "paths", nargs="+", help="Carnets .ipynb ou dossier(s) a analyser."
    )
    parser.add_argument(
        "--json", dest="json_out", action="store_true",
        help="Sortie machine lisible.",
    )
    parser.add_argument(
        "--check", action="store_true",
        help="Sort en 1 si un ecart ERROR est mesure (les ADVISORY ne bloquent pas).",
    )
    parser.add_argument(
        "--advisory", action="store_true",
        help="Ne jamais sortir en 1 (comportement consultatif).",
    )
    args = parser.parse_args(argv)

    reports = [analyse_notebook(path) for path in _collect_paths(args.paths)]
    if args.json_out:
        print(json.dumps(_payload(reports), indent=2, ensure_ascii=False))
    else:
        print(_render_text(reports))
    if args.advisory:
        return 0
    errors = sum(len(r.errors) for r in reports)
    return 1 if (errors and args.check) else 0


if __name__ == "__main__":
    sys.exit(main())
