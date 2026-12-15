#!/usr/bin/env python3
"""Garde d'accord intervalle declare <-> intervalle affiche (#15592).

Origine -- le laisser-passer de #15156
--------------------------------------
#15156 a migre 7 notebooks PyMC vers l'API arviz 1.1 en remplacant
`hdi_prob=0.89` par `ci_prob=0.89`, **sans `ci_kind`**. Or en arviz 1.1
(`arviz_stats`), `ci_kind` a pour defaut `None`, que la bibliotheque resout en
`"eti"` (equal-tailed interval) -- **pas** en `"hdi"`. La migration s'executait
donc sans erreur tout en changeant **l'objet statistique affiche**, pendant que
la prose des notebooks continuait d'annoncer un HDI.

L'issue #15592 nomme elle-meme la mesure manquante :

    "L'absence de garde `(hdi|eti)N_(lb|ub)` <-> prose est le vrai
     laisser-passer de #15156. Un controle peu couteux -- extraire les noms de
     colonnes des sorties, les confronter aux mentions `HDI`/`ETI` du markdown
     -- aurait attrape les deux cas."

CE QUE CE GARDE MESURE, ET POURQUOI PAS LA PROSE
-----------------------------------------------
Deux invariants etaient candidats. La mesure a tranche, pas la preference.

**Retenu -- source declaree -> sortie affichee.** Pour chaque cellule de code
dont les sorties portent une colonne `(hdi|eti)<N>_(lb|ub)`, on lit dans la
SOURCE le type d'intervalle demande (`ci_kind="hdi"`, `hdi_prob=`, `az.hdi(`)
et on le compare a la famille reellement presente dans la sortie. C'est
exactement le mecanisme du defaut : #15156 a change la source sans re-executer,
donc la sortie committée a cesse de correspondre a la source qui la porte --
un manquement C.2/H.1, detectable statiquement, sans executer le notebook.

`az.hdi(` compte parmi les demandes explicites, mais a une condition : que la
sortie porte une colonne HDI et que la cellule ne contient pas `az.summary`.
Quand un resume est present, un calcul HDI voisin ne prouve pas l'origine des
colonnes : le resume sans `ci_kind` garde sa lecture ETI par defaut. Sous
arviz_stats 1.1.0 le vrai HDI d'un resume se calcule par `az.hdi` : `az.summary(..., ci_kind="hdi")` y rend des quantiles a queues
egales sous un nom de HDI (#31207), et l'appel a `az.hdi` est la forme honnete
que ce garde doit reconnaitre.

Second controle -- les VALEURS derriere le nom (#31207)
-------------------------------------------------------
Le controle ci-dessus compare des NOMS. Il est structurellement aveugle au
mensonge jumeau : source `ci_kind="hdi"`, sortie nommee `hdi`, valeurs a queues
egales. Sous arviz_stats 1.1.0, `arviz_stats/summary.py` calcule `.eti(...)` et
n'utilise `ci_kind` que pour NOMMER les colonnes -- `az.summary(...,
ci_kind="hdi")` y rend un ETI sous un nom de HDI. Le nom ne prouve donc rien ;
ce qui prouve, c'est la VERSION qui a produit la sortie. Le garde refuse un
`az.summary` demandant un HDI des lors que le notebook ne porte aucune trace
d'arviz >= 1.3 dans ses sorties commitees. Portee volontairement etroite :
`az.hdi` rend un HDI par construction et `az.plot_dist` passe par
`arviz_plots` -- aucun des deux n'est juge. Une cellule qui calcule AUSSI un
`az.hdi` est ecartee, ses colonnes n'etant plus attribuables au resume.

**Rejete -- prose <-> sortie.** Mesure sur l'arbre entier (`origin/main@
d14b1ac098`) : sur les **18** cellules du depot qui portent une colonne
d'intervalle, **16 n'ont aucune revendication `HDI`/`ETI` en amont**. Le garde
n'aurait donc regarde que 2 cellules sur 18, tout en ouvrant une surface de
faux positifs reelle : `HDI` apparait aussi dans les cellules qui **definissent**
le terme (« HDI = highest density interval ») sans rien revendiquer sur la
sortie affichee. Un garde qui couvre 11 % des cas et crie au loup ailleurs est
un garde qu'on desactive -- lecon #12586 / #15489 defaut 5.

CE QUE CE GARDE NE FAIT PAS
---------------------------
- Il ne juge pas la prose : cf ci-dessus.
- Il ne re-execute rien : il lit l'etat committe. Le second controle couvre le
  mensonge de VALEURS, mais seulement en l'absence de tout temoin de version ;
  un notebook qui imprime 1.3.0 dans une cellule alors que la cellule jugee n'a
  pas ete re-executee sous cette version lui echappe encore.
- Il ne couvre que les colonnes d'intervalle nommees. Un `az.hdi(...)` dont le
  resultat n'est pas affiche en colonne n'est pas vu.
- Il ignore les cellules mixtes (qui demandent explicitement deux types a la
  fois) : ambigues par construction, elles sont denombrees, pas jugees.

PORTEE
------
Arbre ENTIER, pas delta. Mesure de la baseline sur `origin/main@d14b1ac098` :
18 cellules examinees, **0 desaccord**. Un garde bloquant sur un arbre vert ne
fabrique aucun mur rouge -- c'est la condition qui rend le mode bloquant
legitime ici, et elle est verifiee, pas supposee.

Le second controle obeit a la meme condition, par une **dette nommee** plutot
que par un silence : une cellule que le mensonge de valeurs atteint deja est
declaree dans `DEBT`, rattachee a l'issue qui la corrige. Elle est comptee et
affichee, jamais tue ; une nouvelle occurrence rougit ; une dette dont la
cellule a ete corrigee est signalee comme perimee sans faire echouer -- c'est
un nettoyage, pas une porte. `DEBT` est vide : la seule cellule atteinte
(Actuariat-03, cellule 13) a ete corrigee par #31207, qui demande `"eti"` a
`az.summary` et calcule le HDI cite par `az.hdi`.

Usage
-----
    python scripts/notebook_tools/check_interval_kind_consistency.py
    python scripts/notebook_tools/check_interval_kind_consistency.py --json
    python scripts/notebook_tools/check_interval_kind_consistency.py --self-test

Sortie : 0 = aucun desaccord ; 1 = desaccord ; 2 = erreur d'invocation.
Le denombrement des cellules examinees est TOUJOURS imprime : "rien trouve" et
"rien regarde" ne doivent jamais se confondre.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
NOTEBOOKS = REPO_ROOT / "MyIA.AI.Notebooks"

#: Famille d'intervalle portee par une colonne de sortie, p.ex. `hdi89_lb`.
COLUMN = re.compile(r"\b(hdi|eti)(\d+)_(lb|ub)\b", re.I)

#: Appels arviz qui acceptent le choix du type d'intervalle. Restreindre a ces
#: appelants evite de lire un `ci_kind=` qui appartiendrait a autre chose.
CALLERS = re.compile(r"\baz\.(summary|plot_dist|plot_posterior|plot_forest"
                     r"|plot_ppc|plot_elpd|hdi|plot_hdi|hdpi)\s*\(")

#: Declarations explicites du type d'intervalle.
KIND_HDI = re.compile(r"""ci_kind\s*=\s*['"]hdi['"]""", re.I)
KIND_ETI = re.compile(r"""ci_kind\s*=\s*['"]eti['"]""", re.I)
LEGACY_HDI_PROB = re.compile(r"\bhdi_prob\s*=")
#: Fonctions qui rendent un HDI par construction : les appeler, c'est demander un
#: HDI, quel que soit le nom de leur argument de niveau (`prob` sous arviz_stats,
#: ou positionnel -- `hdi_prob` y est refuse depuis arviz_stats 1.0).
HDI_FUNCTION = re.compile(r"\baz\.(hdi|plot_hdi|hdpi)\s*\(", re.I)
CI_PROB = re.compile(r"\bci_prob\s*=")

#: Dossiers hors corpus pedagogique (libs vendorees, lakes externes).
EXCLUDED = ("/.lake/", "/_peters/")

#: Le defaut d'arviz 1.1 : `ci_kind=None` est resolu en intervalle equal-tailed.
#: C'est CE defaut qui a rendu #15156 silencieux, donc c'est lui qu'on encode.
DEFAULT_KIND = "eti"

# --- provenance des VALEURS derriere un nom de colonne (#31207) --------------
#
# Le premier controle compare des NOMS : il attrape une sortie restee en `hdi`
# apres que la source est passee au defaut `eti`. Il est structurellement
# aveugle au mensonge inverse -- source `ci_kind="hdi"`, sortie nommee `hdi`,
# valeurs a queues egales. Sous arviz_stats 1.1.0,
# `arviz_stats/summary.py` calcule `.eti(...)` et n'utilise `ci_kind` que pour
# NOMMER les colonnes : `az.summary(..., ci_kind="hdi")` y rend un ETI sous un
# nom de HDI. Le nom ne prouve donc rien ; ce qui prouve, c'est la VERSION qui
# a produit la sortie.

#: Premiere version dont `ci_kind="hdi"` rend de vraies bornes.
TRUE_HDI_SINCE = (1, 3, 0)

#: Le seul appelant dont le chemin de calcul est defaillant. Les autres sont
#: hors scope, mesure et non suppose : `az.hdi` rend un HDI par construction, et
#: `az.plot_dist(ci_kind="hdi")` passe par `arviz_plots`, non touche.
SUMMARY_CALL = re.compile(r"\baz\.summary\s*\(")

#: Version d'arviz imprimee dans une sortie, p.ex. `ArviZ version : 1.3.0`.
VERSION_SHOWN = re.compile(r"arviz[^0-9\n]{0,24}(\d+)\.(\d+)\.(\d+)", re.I)

#: Dettes nommees : les cellules dont le mensonge est deja trace a une issue.
#: Une dette ne fait pas rougir le garde -- un garde bloquant sur un arbre vert
#: ne fabrique aucun mur rouge -- et sa cle est (chemin, index de cellule) pour
#: qu'elle meure d'elle-meme quand la cellule est corrigee.
#: Correction attendue sous `arviz_stats` 1.1.0 (#31207) : demander `"eti"` a
#: `az.summary`, et calculer par `az.hdi` tout HDI cite.
DEBT: dict[tuple[str, int], str] = {}


def _iter_notebooks(root: Path = NOTEBOOKS):
    for nb in sorted(root.rglob("*.ipynb")):
        if any(x in nb.as_posix() for x in EXCLUDED):
            continue
        yield nb


def _cell_source(cell: dict) -> str:
    return "".join(cell.get("source", []))


def _shown(nb_path: Path) -> str:
    """Chemin affichable : relatif au depot quand il y est, absolu sinon."""
    try:
        return nb_path.relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return nb_path.as_posix()


def output_kinds(cell: dict) -> set[str]:
    """Familles d'intervalle presentes dans les SORTIES commitees de la cellule."""
    kinds: set[str] = set()
    for out in cell.get("outputs", []) or []:
        for m in COLUMN.finditer(json.dumps(out)):
            kinds.add(m.group(1).lower())
    return kinds


def declared_kinds(source: str) -> set[str]:
    """Familles que la SOURCE demande explicitement.

    Un appel d'intervalle sans `ci_kind` (ni `hdi_prob` legacy) ne demande rien
    d'explicite : il retombe sur le defaut de la bibliotheque, qui est encode
    separement (`DEFAULT_KIND`) pour que la part de deduction reste visible.
    """
    kinds: set[str] = set()
    if KIND_HDI.search(source) or LEGACY_HDI_PROB.search(source):
        kinds.add("hdi")
    if KIND_ETI.search(source):
        kinds.add("eti")
    return kinds


def examines_interval(source: str) -> bool:
    """La source porte-t-elle un appel qui produit un intervalle ?"""
    return bool(CALLERS.search(source) or CI_PROB.search(source))


def summary_asks_hdi(source: str) -> bool:
    """`az.summary` est-il appele ET lui demande-t-on un HDI explicitement ?

    C'est la seule forme dont le chemin de calcul est defaillant sous 1.1.0. Un
    `az.summary` sans `ci_kind` n'est pas concerne : il annonce deja un ETI, et
    le premier controle le juge deja.
    """
    return bool(SUMMARY_CALL.search(source)
                and (KIND_HDI.search(source) or LEGACY_HDI_PROB.search(source)))


def evidence_versions(doc: dict) -> list[tuple[int, int, int]]:
    """Versions d'arviz imprimees par les sorties commitees du notebook.

    Un notebook s'execute dans un seul processus : la version imprimee par une
    cellule vaut pour toutes les autres. C'est le seul temoin de provenance
    lisible sans re-executer.
    """
    found: set[tuple[int, int, int]] = set()
    for cell in doc.get("cells", []):
        blob = json.dumps(cell.get("outputs", []) or [])
        for m in VERSION_SHOWN.finditer(blob):
            found.add((int(m.group(1)), int(m.group(2)), int(m.group(3))))
    return sorted(found)


def unproven_summary_hdi(doc: dict, shown_path: str) -> list[dict]:
    """Cellules ou `az.summary` demande un HDI sans que la version le prouve.

    Un HDI demande a `az.summary` n'est un vrai HDI qu'a partir d'arviz 1.3 ;
    avant, la colonne `hdi<N>` porte des quantiles a queues egales (#31207). Le
    nom de la colonne ne prouve donc rien : faute de temoin de version dans les
    sorties du notebook, le garde refuse de le croire.
    """
    versions = evidence_versions(doc)
    proven = any(v >= TRUE_HDI_SINCE for v in versions)
    hits: list[dict] = []
    for idx, cell in enumerate(doc.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        if "hdi" not in output_kinds(cell):
            continue
        source = _cell_source(cell)
        if not summary_asks_hdi(source):
            continue
        if HDI_FUNCTION.search(source):
            # La cellule calcule AUSSI un HDI par `az.hdi` : les colonnes
            # affichees ne sont plus attribuables au resume. Le garde ne juge
            # que ce qu'il peut attribuer.
            continue
        if proven:
            continue
        hits.append({"file": shown_path, "cell": idx, "versions": versions})
    return hits


def examine(nb_path: Path) -> tuple[list[dict], dict]:
    """Rend (desaccords, compteurs) pour un notebook.

    Un desaccord est enregistre quand la famille attendue -- celle que la
    source demande, ou le defaut de la bibliotheque si elle ne demande rien --
    n'apparait dans AUCUNE colonne de sortie de la cellule.

    Trois lectures de la source, par ordre de priorite : les types nommes
    (`ci_kind=`, `hdi_prob=`) ; a defaut, une fonction a HDI (`az.hdi`,
    `az.plot_hdi`, `az.hdpi`) quand la sortie porte une colonne HDI et que la
    cellule ne contient pas de resume ; a defaut, le defaut de la bibliotheque.
    """
    try:
        doc = json.loads(nb_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        return [], {"unreadable": 1, "detail": str(exc)}

    shown = _shown(nb_path)

    issues: list[dict] = []
    counts = {"cells": 0, "explicit": 0, "default": 0, "ambiguous": 0}
    for idx, cell in enumerate(doc.get("cells", [])):
        if cell.get("cell_type") != "code":
            continue
        shown_kinds = output_kinds(cell)
        if not shown_kinds:
            continue
        counts["cells"] += 1
        source = _cell_source(cell)
        declared = declared_kinds(source)
        if (not declared and "hdi" in shown_kinds and HDI_FUNCTION.search(source)
                and not re.search(r"\baz\.summary\s*\(", source)):
            # En presence d'un resume, le HDI calcule a cote ne prouve pas que
            # ses colonnes proviennent de ce calcul plutot que du resume.
            declared = {"hdi"}
        if len(declared) > 1:
            counts["ambiguous"] += 1
            continue
        if declared:
            expected = next(iter(declared))
            counts["explicit"] += 1
        elif examines_interval(source):
            expected = DEFAULT_KIND
            counts["default"] += 1
        else:
            # Aucune source d'intervalle identifiable (sortie heritee d'un
            # appel non reconnu) : rien a confronter, on ne juge pas.
            continue
        if expected not in shown_kinds:
            issues.append({
                "file": shown,
                "cell": idx,
                "expected": expected,
                "shown": sorted(shown_kinds),
                "basis": "explicit" if declared else "library-default",
            })
    return issues, counts


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="Refuser un notebook dont les colonnes d'intervalle "
                    "affichees ne correspondent pas au type demande par la "
                    "source (#15592).")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--root", default=str(NOTEBOOKS),
                    help="racine a scanner (defaut : MyIA.AI.Notebooks)")
    a = ap.parse_args(argv)

    issues: list[dict] = []
    debts: list[dict] = []
    seen_debt: set[tuple[str, int]] = set()
    totals = {"cells": 0, "explicit": 0, "default": 0, "ambiguous": 0,
              "notebooks": 0, "unreadable": 0, "hdi_summary": 0}
    for nb in _iter_notebooks(Path(a.root)):
        found, counts = examine(nb)
        totals["notebooks"] += 1
        totals["unreadable"] += counts.get("unreadable", 0)
        for k in ("cells", "explicit", "default", "ambiguous"):
            totals[k] += counts.get(k, 0)
        issues.extend(found)
        # Second controle, sur les VALEURS : voir la section « provenance ».
        try:
            doc = json.loads(nb.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue  # deja compte par `examine`
        for hit in unproven_summary_hdi(doc, _shown(nb)):
            totals["hdi_summary"] += 1
            key = (hit["file"], hit["cell"])
            reason = DEBT.get(key)
            if reason:
                seen_debt.add(key)
                debts.append({**hit, "debt": reason})
            else:
                issues.append({**hit, "rule": "hdi-non-prouve"})
    stale = [k for k in DEBT if k not in seen_debt]

    if a.json:
        print(json.dumps({"totals": totals, "issues": issues, "debt": debts,
                          "stale_debt": [list(k) for k in stale]},
                         ensure_ascii=False, indent=2))
        return 1 if issues else 0

    print("notebooks lus : %d   cellules a colonne d'intervalle : %d "
          "(declare explicite=%d, defaut=%d, mixte ecarte=%d)   "
          "resumes demandant un HDI : %d"
          % (totals["notebooks"], totals["cells"], totals["explicit"],
             totals["default"], totals["ambiguous"], totals["hdi_summary"]))
    if totals["unreadable"]:
        print("   (%d notebook(s) illisible(s) -- ignores, comptes)"
              % totals["unreadable"])
    for it in debts:
        print("   DETTE %s cellule %d : resume HDI sans preuve de version, "
              "declaree -- %s" % (it["file"], it["cell"], it["debt"]))
    for key in stale:
        print("   DETTE PERIMEE %s cellule %d : plus de cellule fautive a cet "
              "endroit, la declaration peut etre retiree (nettoyage, pas une "
              "porte)." % key)
    if not totals["cells"] and not totals["hdi_summary"]:
        print("VERDICT: OK -- aucune cellule a colonne d'intervalle, rien a "
              "verifier.")
        return 0
    if not issues:
        print("VERDICT: OK -- les intervalles affiches correspondent au type "
              "demande par la source.")
        return 0
    print("")
    print("VERDICT: INTERVALLE AFFICHE != INTERVALLE DECLARE (%d)" % len(issues))
    print("")
    for it in issues:
        if it.get("rule") == "hdi-non-prouve":
            seen = ", ".join(".".join(str(x) for x in v)
                             for v in it["versions"]) or "aucune"
            print("   %s cellule %d : `az.summary(ci_kind=\"hdi\")` affiche des "
                  "colonnes HDI sans preuve de version (versions imprimees : "
                  "%s)" % (it["file"], it["cell"], seen))
            continue
        print("   %s cellule %d : source demande %s, sortie porte %s (%s)"
              % (it["file"], it["cell"], it["expected"].upper(),
                 "/".join(k.upper() for k in it["shown"]), it["basis"]))
    print("")
    print("En arviz 1.1, `ci_kind` vaut None par defaut et la bibliotheque le "
          "resout en intervalle equal-tailed ('eti'). Un `ci_prob=` sans "
          "`ci_kind` affiche donc un ETI, pas un HDI.")
    if any(it.get("rule") == "hdi-non-prouve" for it in issues):
        print("Sous arviz_stats 1.1.0, `az.summary(..., ci_kind=\"hdi\")` "
              "calcule un intervalle a queues egales et le NOMME `hdi<N>` : le "
              "nom de la colonne ne prouve rien (#31207). Demander \"eti\" a "
              "`az.summary` et calculer le HDI cite par `az.hdi`, ou re-executer "
              "sous arviz >= 1.3 ; sans re-execution, aucune version n'est lisible "
              "dans le notebook.")
    print("Corriger la SOURCE (`ci_kind=\"hdi\"`) puis RE-EXECUTER : changer "
          "la source sans re-executer laisse une sortie qui ne correspond plus "
          "au code qui la porte (C.2/H.1). Jamais de retouche manuelle de la "
          "sortie.")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
