"""Garde #28606 -- aucun modele de chat obsolete ne doit attester dans les SORTIES.

Pendant du garde de SOURCE ``check_obsolete_chat_model.py`` : celui-ci analyse
le chemin d'execution (les appels ecrits dans le code), celui-la analyse ce que
le carnet **montre a l'ecran** une fois execute, c'est-a-dire ses sorties
commitees. La famille « sorties commitees » n'etait couverte par aucun garde
automatique : elle n'a ete trouvee qu'a la main, par un ``git grep`` sur les
sorties (constat de la lane ``myia-po-2026:CoursIA-2``, issue #28606 volet 4).

Trois classes de #22783, transposees aux sorties :

  EXECUTION    la sortie provient d'une cellule qui est un SITE D'APPEL chat
               (``*.chat.completions.create``, ``*.responses.create``,
               ``ChatCompletion.create``, ``dspy.LM(...)``, ``ChatOpenAI(...)``
               ou HTTP brut ``chat/completions``) et elle nomme un identifiant
               de la liste obsolete chat : le carnet atteste, a l'ecran, un
               modele que la regle interdit. C'est la classe qui ROUGIT sous
               ``--strict``.
  DOC_MENTION  la sortie nomme un modele obsolete mais la cellule qui la
               produit n'est pas un site d'appel : une configuration imprimee,
               une sonde ``/models``, une table de correspondance. Advisory,
               sans effet sur l'exit, comme le tier documentaire de la source.
  SPECIFIQUE   modeles TTS / transcribe / realtime / embeddings : jamais
               signales. L'appariement est EXACT (jamais par prefixe -- un
               prefixe ``gpt-4o`` accuserait ``gpt-4o-mini-tts``), et ces
               familles ne figurent pas dans la liste obsolete chat.

Exemption declaree, jamais silencieuse
--------------------------------------

Un carnet peut **declarer** que ses sorties nomment un modele obsolete pour
raison documentaire : il suffit qu'UNE de ses cellules (markdown compris, donc
sans re-execution) porte l'un des marqueurs reconnus par le garde de source
(``# obsolescence: DOC`` et ses equivalents, voir ``DOC_MARKER_PATTERNS`` du
garde voisin). Les findings EXECUTION du carnet passent alors en classe
``DOC`` : le rapport les **compte et les liste** (jamais un skip muet), ils
n'influencent plus l'exit.

Le marqueur est lu sur le carnet entier, pas sur la cellule : c'est une
declaration de portee, auditable en une ligne, et le compteur d'exemptions du
rapport rend visible ce qu'elle couvre.

Ce que l'organe ne fait pas
---------------------------

  * Il ne corrige rien, il ne re-execute rien : il nomme le carnet, la
    cellule de code, l'index de sortie, le modele et un extrait de la ligne.
    La migration du carnet est une fournee (cf. plan de remediation du body
    de la PR qui a introduit l'organe).
  * Il ne lit pas les ``error``/``traceback`` des sorties : une trace
    d'exception qui cite un modele obsolete n'est pas une attestation
    pedagogique, et l'instrument de sortie adequate est le ratchet d'echecs
    (``check_output_failure_text.py``).
  * Il ne scanne pas les cellules markdown/raw : une mention en prose n'est
    pas une sortie d'execution, c'est la source du carnet, couverte (ou non)
    par le garde de source.

Codes de sortie
---------------

  0  aucune attestation EXECUTION non exemptee (sorties propres, ou seulement
     des DOC_MENTION)
  1  au moins une attestation EXECUTION non exemptee, avec ``--strict``
     seulement -- par defaut l'organe est un census advisory : la baseline du
     2026-12-03 porte une attestation historique (voir le plan de fournees),
     et rougir la CI sur l'existant avant sa migration rendrait la porte
     inutilisable.
  2  argument ou lecture invalide (carnet illisible, chemin absent)

Usage ::

    python scripts/notebook_tools/check_obsolete_chat_model_outputs.py \
        MyIA.AI.Notebooks/GenAI                         # census d'un dossier
    python scripts/notebook_tools/check_obsolete_chat_model_outputs.py \
        --base origin/main a.ipynb b.ipynb              # carnets modifies depuis
    python scripts/notebook_tools/check_obsolete_chat_model_outputs.py \
        --strict --json MyIA.AI.Notebooks
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_obsolete_chat_model import (  # noqa: E402
    DOC_MARKER_PATTERNS,
    OBSOLETE_CHAT_MODELS,
    collect_sources,
    filter_base,
)

#: Formes de site d'appel chat, reprises du perimetre du garde de source. Elles
#: servent ici a decider si la cellule qui a PRODUIT une sortie est un appel
#: reel : c'est ce qui separe EXECUTION de DOC_MENTION.
CALL_SITE_RE = re.compile(
    r"chat\.completions\.create"
    r"|\.responses\.create"
    r"|ChatCompletion\.create"
    r"|dspy\.LM\s*\("
    r"|ChatOpenAI\s*\("
    r"|chat/completions"
)

#: Variante datee d'une base obsolete : ``gpt-4o-mini-2024-07-18`` suit sa base.
DATE_SNAPSHOT_SUFFIX_RE = re.compile(r"-\d{4}-\d{2}-\d{2}$")

#: Longueur maximale de l'extrait de ligne joint a un finding.
EXCERPT_CHARS = 160


def _model_pattern(model: str) -> re.Pattern[str]:
    """Motif d'appariement EXACT, variantes datees comprises.

    Les frontieres excluent ``.``, ``-`` et ``_`` : ``gpt-4o`` ne matche ni
    ``gpt-4o-mini`` (identifiant distinct, liste a part) ni
    ``gpt-4o-mini-tts`` (famille SPECIFIQUE, absente de la liste chat).
    """
    body = re.escape(model)
    return re.compile(
        r"(?<![\w.-])" + body + r"(?:-\d{4}-\d{2}-\d{2})?(?![\w.-])"
    )


def build_patterns(obsolete: frozenset[str]) -> dict[str, re.Pattern[str]]:
    return {model: _model_pattern(model) for model in sorted(obsolete)}


def find_models(text: str, patterns: dict[str, re.Pattern[str]]) -> set[str]:
    """Identifiants obsoletes presents dans ``text``, sans doublon d'imbrication.

    ``gpt-4o-2024-08-06`` figure dans la liste a cote de ``gpt-4o`` : la base
    apparie la variante datee, et l'identifiant complet apparie la meme chaine.
    Un seul finding est rendu -- le plus specifique des deux -- et une variante
    plus longue absorbe la base qu'elle contient.
    """
    claims: list[tuple[int, int, str]] = []
    for model, rx in patterns.items():
        for match in rx.finditer(text):
            claims.append((match.start(), match.end(), model))
    best: dict[tuple[int, int], str] = {}
    for start, end, model in claims:
        key = (start, end)
        if key not in best or len(model) > len(best[key]):
            best[key] = model
    spans = [(start, end, model) for (start, end), model in best.items()]
    return {model for start, end, model in spans
            if not any(s <= start and end <= e and (e - s) > (end - start)
                       for s, e, _ in spans)}


def output_texts(cell: dict) -> list[str]:
    """Textes des sorties d'une cellule code, un element par sortie."""
    texts: list[str] = []
    for out in cell.get("outputs", []) or []:
        kind = out.get("output_type")
        buf: list[str] = []
        if kind == "stream":
            buf.extend(out.get("text", []) or [])
        elif kind in ("execute_result", "display_data"):
            data = out.get("data") or {}
            for mime in ("text/plain", "text/markdown", "text/html"):
                value = data.get(mime)
                if isinstance(value, list):
                    buf.extend(value)
                elif isinstance(value, str):
                    buf.append(value)
        texts.append("".join(buf))
    return texts


def excerpt(text: str, model: str, rx: re.Pattern[str]) -> str:
    """Ligne qui porte l'identifiant, tronquee : la preuve lisible du finding."""
    for line in text.splitlines():
        if rx.search(line):
            line = line.strip()
            return line[:EXCERPT_CHARS]
    return text.strip()[:EXCERPT_CHARS]


def detects_marker(cell: dict) -> bool:
    source = "".join(cell.get("source", []) or [])
    return any(rx.search(source) for rx in DOC_MARKER_PATTERNS)


def analyze_notebook_outputs(path: Path,
                             patterns: dict[str, re.Pattern[str]]) -> dict:
    """Scanne les sorties d'un carnet et classe chaque attestation.

    Leve ``ValueError`` sur un JSON invalide : l'appelant decide si c'est une
    erreur (``exit 2``) ou un carnet saute dans un census de masse.
    """
    notebook = json.loads(path.read_text(encoding="utf-8"))
    cells = notebook.get("cells", []) or []
    declared = any(detects_marker(cell) for cell in cells)

    execution: list[dict] = []
    mentions: list[dict] = []
    exempted: list[dict] = []
    code_cells = 0
    outputs_scanned = 0

    for index, cell in enumerate(cells):
        if cell.get("cell_type") != "code":
            continue
        code_cells += 1
        source = "".join(cell.get("source", []) or [])
        is_call_site = bool(CALL_SITE_RE.search(source))
        for out_index, text in enumerate(output_texts(cell)):
            if not text:
                continue
            outputs_scanned += 1
            models = find_models(text, patterns)
            if not models:
                continue
            for model in sorted(models):
                finding = {
                    "notebook": path.as_posix(),
                    "cell": index,
                    "output": out_index,
                    "model": model,
                    "excerpt": excerpt(text, model, patterns[model]),
                }
                if not is_call_site:
                    finding["class"] = "DOC_MENTION"
                    mentions.append(finding)
                elif declared:
                    finding["class"] = "DOC"
                    exempted.append(finding)
                else:
                    finding["class"] = "EXECUTION"
                    execution.append(finding)

    return {
        "notebook": path.as_posix(),
        "code_cells": code_cells,
        "outputs_scanned": outputs_scanned,
        "declared_doc": declared,
        "execution": execution,
        "mentions": mentions,
        "exempted": exempted,
    }


def run(paths: list[str], base: str | None,
        obsolete: frozenset[str]) -> tuple[list[dict], str | None, list[str]]:
    """Rend ``(rapports, merge_base, sautes)`` ; ``sautes`` liste les illisibles."""
    patterns = build_patterns(obsolete)
    sources = [(p, kind) for p, kind in collect_sources(paths)
               if kind == "notebook"]
    merge_base = None
    if base:
        sources, merge_base = filter_base(sources, base)
    reports: list[dict] = []
    skipped: list[str] = []
    for path, _kind in sources:
        try:
            reports.append(analyze_notebook_outputs(path, patterns))
        except (json.JSONDecodeError, UnicodeDecodeError, OSError) as exc:
            skipped.append(f"{path.as_posix()}: {exc}")
    return reports, merge_base, skipped


def print_text(reports: list[dict], merge_base: str | None,
               skipped: list[str]) -> None:
    execution = [f for r in reports for f in r["execution"]]
    mentions = [f for r in reports for f in r["mentions"]]
    exempted = [f for r in reports for f in r["exempted"]]
    cells = sum(r["code_cells"] for r in reports)
    outputs = sum(r["outputs_scanned"] for r in reports)
    print(f"Carnets scannes            : {len(reports)}"
          + (f" (depuis {merge_base})" if merge_base else ""))
    print(f"Cellules de code           : {cells} | sorties lues : {outputs}")
    print(f"EXECUTION (attestations)   : {len(execution)}")
    print(f"DOC_MENTION (advisory)     : {len(mentions)}")
    print(f"DOC (declarees, exemptees) : {len(exempted)}")
    for finding in execution:
        print(f"  [EXECUTION] {finding['notebook']} cell {finding['cell']} "
              f"sortie {finding['output']} : {finding['model']}")
        print(f"              {finding['excerpt']}")
    for finding in mentions:
        print(f"  [DOC_MENTION] {finding['notebook']} cell {finding['cell']} "
              f"sortie {finding['output']} : {finding['model']}")
    declared = {r["notebook"]: sum(1 for f in r["exempted"]) for r in reports
                if r["declared_doc"]}
    for notebook, count in sorted(declared.items()):
        print(f"  [DOC] {notebook} : marqueur declare, {count} attestation(s) "
              f"couvertes")
    for line in skipped:
        print(f"  [SAUTE] {line}", file=sys.stderr)
    print("-- limites : sorties de cellules de code seulement (markdown/raw non "
          "scannees) ; error/traceback exclus ; appariement exact, variantes "
          "datees comprises.")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Detecte les modeles de chat obsoletes attestes dans les "
                    "SORTIES commitees (issue #28606 volet 4).")
    parser.add_argument("paths", nargs="+",
                        help="carnets .ipynb ou dossiers a scanner")
    parser.add_argument("--json", action="store_true", dest="as_json",
                        help="sortie JSON structuree")
    parser.add_argument("--obsolete", action="append", default=[],
                        metavar="MODEL",
                        help="identifiant obsolete additionnel (exact)")
    parser.add_argument("--base", metavar="REF",
                        help="ne scanner que les carnets modifies depuis "
                             "merge-base(REF, HEAD)")
    parser.add_argument("--strict", action="store_true",
                        help="exit 1 sur une attestation EXECUTION non "
                             "exemptee (advisory par defaut)")
    args = parser.parse_args(argv)

    obsolete = frozenset(OBSOLETE_CHAT_MODELS) | frozenset(args.obsolete)
    try:
        reports, merge_base, skipped = run(args.paths, args.base, obsolete)
    except (FileNotFoundError, ValueError, RuntimeError) as exc:
        print(f"ERREUR: {exc}", file=sys.stderr)
        return 2

    execution = [f for r in reports for f in r["execution"]]
    mentions = [f for r in reports for f in r["mentions"]]
    exempted = [f for r in reports for f in r["exempted"]]

    if args.as_json:
        print(json.dumps({
            "tool": "check_obsolete_chat_model_outputs",
            "rule": "issue #28606 volet 4 + docs/genai/model-mapping-openai.md",
            "merge_base": merge_base,
            "obsolete_models": sorted(obsolete),
            "execution": execution,
            "doc_mentions": mentions,
            "exempted_doc": exempted,
            "skipped": skipped,
            "stats": {
                "notebooks": len(reports),
                "code_cells": sum(r["code_cells"] for r in reports),
                "outputs_scanned": sum(r["outputs_scanned"] for r in reports),
                "declared_doc_notebooks": sum(1 for r in reports
                                              if r["declared_doc"]),
            },
        }, ensure_ascii=False, indent=2))
    else:
        print_text(reports, merge_base, skipped)

    if args.strict and execution:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
