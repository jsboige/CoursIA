"""Cliquet : un graphe de facteurs committe ne doit pas porter de libelles par defaut.

Issue #30139 (section 0 et cible 7). Le compilateur Infer.NET nomme lui-meme
toute variable sans `.Named("...")` : `vdouble24`, `vbool59`, `vDiscrete2`,
`vdouble[]48[doc]`. Ce nom s'affiche tel quel sur le noeud du graphe de
facteurs, et l'etudiant ne peut pas le relier a une variable de son code.
Mesure de pose (main, 2026-12-03) : 243 libelles par defaut dans 33 figures de
14 carnets -- et un graphe horodate produit par `ShowFactorGraph = true` en
porte aussi, hors des figures committes.

Aucun garde existant ne lit les libelles d'un SVG committe : les ratchets
voisins mesurent le VOLUME de sortie (check_output_collapse), le texte
d'echec (check_output_failure_text), la source (check_source_collapse) ; le
census de graphes de #30139 est le premier a lire le contenu d'une figure.
L'organe comble l'axe : un carnet qui produit un graphe de facteurs ne doit
pas en AUGMENTER le nombre de libelles par defaut.

Semantique (cliquet base vs PR, meme contrat que les freres) :

- perimetre : les carnets modifies par la PR (`git diff` merge-base..HEAD),
  filtres par `EXCLUDE_MARKERS` comme les freres ; les renommages sont lus a
  leur chemin de base (`renamed_notebooks`) pour ne pas passer pour un ajout ;
- une FIGURE = une sortie de cellule portant un SVG, dans l'une des deux
  representations que les carnets emploient (`image/svg+xml`, ou `text/html`
  contenant `<svg>`). Les deux ensemble ne comptent qu'UNE fois : une PR qui
  ajoute la representation SVG a une sortie qui n'avait que le HTML ne doit
  pas voir ses libelles doubles ;
- FINDING : le nombre de libelles par defaut de la TETE depasse celui de la
  BASE pour un meme carnet. Un carnet AJOUTE par la PR est juge (base = 0) :
  c'est par la qu'un carnet neuf entrerait avec le defaut. Un carnet supprime
  n'a pas de tete et n'est pas juge ;
- une figure dont la sortie a ete legitiment reduite ou retiree ne produit
  jamais de finding (le compte baisse) ;
- l'organe LIT et COMPTE : il ne reecrit aucune sortie, ne devine aucune
  intention. Le remede est dans le code du carnet, une ligne par noeud :
  `Variable<T>.Named("...")` (formes mesurees dans #30139 section 0).

Usage:
    python check_factor_graph_default_labels.py <base-ref> [--json]
    python check_factor_graph_default_labels.py --all [--json]
    python check_factor_graph_default_labels.py --self-test

Le ref de base est resolu en merge-base(base-ref, HEAD), comme les freres.
`--all` est un INVENTAIRE (diagnostic, exit 0) : chaque carnet dont une figure
porte des libelles par defaut y apparait avec leur liste ; c'est la liste de
travail des fournees de #30139, pas un verdict de PR.

Exit 1 si au moins un carnet modifie augmente son compte. `--json` rend la
structure complete (figures, comptes, libelles fautifs) pour la calibration.
"""

from __future__ import annotations

import argparse
import html
import json
import re
import sys

from pathlib import Path

# Le plomberie git est partagee avec les freres (#15327) : un seul
# implementation de "ce qui a change entre le merge-base et HEAD".
from check_output_failure_text import (
    EXCLUDE_MARKERS,
    changed_notebooks,
    git,
    read_notebook_at,
    renamed_notebooks,
    resolve_base,
)

# La forme d'un nom fabrique par le compilateur : `v` + un type Infer.NET +
# un numero, avec les suffixes observes dans les graphes du depot
# (`vdouble[]48[doc]`, `vdouble[]1[vint[]0[index2]]`, `vdouble[]2[index2]`).
#
# Le type est enumere, PAS un `[A-Za-z]+` libre (le motif publie dans #30139) :
# `variance2`, `volume3` sont des noms d'auteur et ne doivent pas rougir.
# Les types connus a ce jour sont ceux que le compilateur ecrit en minuscules
# (bool, int, double, string, ...) et ceux de l'API avec une majuscule
# (Discrete, Gaussian, Gamma, Bernoulli, Dirichlet, Vector, Matrix,
# PositiveDefiniteMatrix, ...). Une majuscule inconnue est acceptee : un type
# futur (`vTruncatedGaussian59`) doit etre attrape sans modification ici.
#
# La queue apres le numero est une CLASSE DE CARACTERES, pas un groupe
# imbrique `(?:\[.*\])*` : ce dernier backtrackait exponentiellement sur
# `vA0[][]...` (alerte CodeQL `py/redos` sur la PR #30183, ligne 86). Une
# classe lineaire accepte les memes suffixes mesures (`[doc]`, `[index2]`,
# `[vint[]0[index2]]`, `==index2`) sans ambiguite.
DEFAULT_LABEL_RE = re.compile(
    r"^v(?:[A-Z][A-Za-z]*|bool|int|double|string|char|long|float|decimal)"
    r"(?:\[\])*\d+[\w\[\]=.\-]*$"
)

# Une sortie `text/html` n'est une figure que si elle porte reellement le SVG
# inline (les carnets affichent aussi des tables HTML sans rapport).
SVG_MARKER = "<svg"

_TEXT_RE = re.compile(r"<text\b[^>]*>(.*?)</text>", re.S)
_TAG_RE = re.compile(r"<[^>]+>")


def _as_text(value) -> str:
    """Contenu d'une entree nbformat, scalaire ou liste de lignes."""
    if value is None:
        return ""
    if isinstance(value, list):
        return "".join(str(part) for part in value)
    return str(value)


def figure_svgs(nb: dict):
    """Yield (index de cellule, contenu SVG) pour chaque figure d'un carnet.

    Une figure est une SORTIE, pas une representation : quand une sortie
    porte `image/svg+xml` ET `text/html`, seul le premier est lu (meme figure,
    meme libelles). Le HTML n'est lu qu'en repli, quand le SVG brut manque.
    """
    for index, cell in enumerate(nb.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        for output in cell.get("outputs", []):
            data = output.get("data") or {}
            svg = _as_text(data.get("image/svg+xml"))
            if not svg:
                candidate = _as_text(data.get("text/html"))
                svg = candidate if SVG_MARKER in candidate else ""
            if svg:
                yield index, svg


def labels_in_svg(svg: str) -> list[str]:
    """Etiquettes `<text>` d'un SVG Graphviz, entites decodees, vides exclues."""
    labels = []
    for match in _TEXT_RE.finditer(svg):
        text = html.unescape(_TAG_RE.sub("", match.group(1))).strip()
        if text:
            labels.append(text)
    return labels


def default_labels(svg: str) -> list[str]:
    """Libelles d'un SVG qui portent la forme d'un nom fabrique."""
    return [label for label in labels_in_svg(svg) if DEFAULT_LABEL_RE.match(label)]


def count_default_labels(nb) -> dict:
    """Compte les figures et les libelles par defaut d'un carnet.

    Une entree absente ou illisible (None) vaut un carnet vide : la base d'un
    carnet ajoute par la PR, et c'est ce zero qui rend le finding possible.
    """
    result = {"figures": 0, "labels": 0, "offenders": []}
    if not isinstance(nb, dict):
        return result
    offenders = set()
    for _, svg in figure_svgs(nb):
        result["figures"] += 1
        found = default_labels(svg)
        result["labels"] += len(found)
        offenders.update(found)
    result["offenders"] = sorted(offenders)
    return result


def evaluate(path: str, base_nb, head_nb) -> dict:
    """Verdict d'un carnet : finding si la tete AUGMENTE le compte de base."""
    head = count_default_labels(head_nb)
    base = count_default_labels(base_nb)
    return {
        "path": path,
        "base": base,
        "head": head,
        "judged": base_nb is not None or head["figures"] > 0,
        "finding": head["labels"] > base["labels"],
        "delta": head["labels"] - base["labels"],
    }


def census() -> list[dict]:
    """Inventaire de tous les carnets suivis, hors chemins exclus.

    Lit l'arbre de travail (`git ls-files`), pas une ref : c'est l'etat courant
    du depot que la liste de travail de #30139 decrit.
    """
    listing = git("ls-files", "*.ipynb")
    paths = []
    for line in (listing or "").splitlines():
        posix = line.strip().replace("\\", "/")
        if posix and not any(marker in "/" + posix for marker in EXCLUDE_MARKERS):
            paths.append(posix)
    rows = []
    for path in sorted(paths):
        nb = read_notebook_at(None, path)
        if nb is None:
            print(f"WARN carnet illisible, ignore : {path}", file=sys.stderr)
            continue
        counts = count_default_labels(nb)
        if counts["labels"]:
            rows.append({"path": path, **counts})
    return rows


def _format_rows(rows: list[dict]) -> str:
    lines = []
    for row in rows:
        base = row["base"]["labels"]
        head = row["head"]["labels"]
        mark = "FAIL" if row["finding"] else "ok"
        lines.append(
            f"  [{mark}] {row['path']}: libelles par defaut {base} -> {head} "
            f"(figures {row['base']['figures']} -> {row['head']['figures']})")
        if row["finding"] and row["head"]["offenders"]:
            shown = ", ".join(row["head"]["offenders"][:12])
            more = "" if len(row["head"]["offenders"]) <= 12 else ", ..."
            lines.append(f"         a nommer via Variable<T>.Named(\"...\") : {shown}{more}")
    return "\n".join(lines)


def _format_census(rows: list[dict]) -> str:
    """Ligne d'inventaire : pas de verdict base/tete, seulement l'etat mesure."""
    lines = []
    for row in sorted(rows, key=lambda item: (-item["labels"], item["path"])):
        lines.append(f"  {row['path']}: {row['labels']} libelle(s) dans {row['figures']} figure(s)")
        if row["offenders"]:
            shown = ", ".join(row["offenders"][:12])
            more = "" if len(row["offenders"]) <= 12 else ", ..."
            lines.append(f"      formes : {shown}{more}")
    return "\n".join(lines)


def self_test() -> int:
    """Controles positifs et negatifs, sans git et sans noyau."""
    def svg(*labels: str) -> str:
        body = "".join(f'<text x="1" y="1">{html.escape(label)}</text>' for label in labels)
        return f'<svg xmlns="http://www.w3.org/2000/svg">{body}</svg>'

    def notebook(*svgs: str) -> dict:
        return {"cells": [{"cell_type": "code", "outputs": [
            {"output_type": "display_data", "data": {"image/svg+xml": text}}
            for text in svgs]}]}

    positive = svg("vbool12", "vdouble24", "vDiscrete2", "vdouble[]48[doc]",
                   "vdouble[]1[vint[]0[index2]]", "dureeDemain")
    got = default_labels(positive)
    expected = ["vbool12", "vdouble24", "vDiscrete2", "vdouble[]48[doc]",
                "vdouble[]1[vint[]0[index2]]"]
    if got != expected:
        print(f"SELF-TEST FAIL positif : {got!r} != {expected!r}", file=sys.stderr)
        return 1

    negative = svg("dureeDemain", "Gaussian", "0,5", "bruits[composante]",
                   "variance2", "volume3", "vMax", "v2", "P1_devant_P2")
    got = default_labels(negative)
    if got:
        print(f"SELF-TEST FAIL negatif : {got!r} (attendu vide)", file=sys.stderr)
        return 1

    # Une sortie qui porte les deux representations ne compte qu'une figure.
    both = {"cells": [{"cell_type": "code", "outputs": [{
        "output_type": "display_data",
        "data": {"image/svg+xml": svg("vbool1"), "text/html": "<div>" + svg("vbool1") + "</div>"},
    }]}]}
    counts = count_default_labels(both)
    if counts != {"figures": 1, "labels": 1, "offenders": ["vbool1"]}:
        print(f"SELF-TEST FAIL double representation : {counts!r}", file=sys.stderr)
        return 1

    # Le verdict compare, il ne mesure pas : egalite et baisse sont vertes,
    # une hausse rougit, un carnet ajoute est juge (base vide = 0).
    cases = [
        (notebook(svg("vbool1")), notebook(svg("vbool1", "vbool2")), True),
        (notebook(svg("vbool1", "vbool2")), notebook(svg("vbool1")), False),
        (notebook(svg("vbool1")), notebook(svg("dureeDemain")), False),
        (None, notebook(svg("vbool1")), True),
        (notebook(svg("dureeDemain")), notebook(svg("dureeDemain")), False),
    ]
    for index, (base_nb, head_nb, expected_finding) in enumerate(cases):
        verdict = evaluate("cas-%d" % index, base_nb, head_nb)
        if verdict["finding"] != expected_finding:
            print(f"SELF-TEST FAIL verdict cas {index} : {verdict!r}", file=sys.stderr)
            return 1

    print("self-test ok : positifs detectes, noms d'auteur silencieux, "
          "double representation comptee une fois, verdict base/tete conforme")
    return 0


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("base", nargs="?", help="ref de base (merge-base avec HEAD)")
    parser.add_argument("--all", action="store_true", dest="census_all",
                        help="inventaire de tous les carnets (diagnostic, exit 0)")
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    if args.census_all:
        rows = census()
        total = sum(row["labels"] for row in rows)
        if args.as_json:
            print(json.dumps({"notebooks": rows, "total_labels": total}, ensure_ascii=False, indent=2))
        else:
            print(f"Census des libelles par defaut : {total} dans {len(rows)} carnets")
            print(_format_census(rows))
        return 0

    if not args.base:
        parser.error("ref de base requis (ou --all / --self-test)")

    base = resolve_base(args.base)
    renames = renamed_notebooks(base)
    rows = []
    for path in changed_notebooks(base):
        base_path = renames.get(path, path)
        base_nb = read_notebook_at(base, base_path)
        head_nb = read_notebook_at(None, path)
        if head_nb is None:
            continue
        rows.append(evaluate(path, base_nb, head_nb))

    regressed = [row for row in rows if row["finding"]]
    if args.as_json:
        print(json.dumps({"base": base, "notebooks": rows,
                          "regressed": [row["path"] for row in regressed]},
                         ensure_ascii=False, indent=2))
    else:
        judged = [row for row in rows if row["judged"]]
        print(f"Graphes de facteurs : {len(judged)} carnet(s) modifie(s) lus, "
              f"{len(regressed)} en hausse de libelles par defaut")
        if judged:
            print(_format_rows(judged))
    if regressed:
        print(f"\nFAIL : {len(regressed)} carnet(s) ajoutent des libelles par defaut "
              f"du compilateur Infer.NET -- nommez les noeuds (Variable<T>.Named(\"...\")) "
              f"et re-executez le carnet (issue #30139).", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
