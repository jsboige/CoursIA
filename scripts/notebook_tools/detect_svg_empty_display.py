#!/usr/bin/env python3
r"""Detecte les cellules .NET qui `display()` un chart SVG mais produisent un output VIDE (figure BLANCHE sur GitHub/nbviewer).

Pourquoi cet outil existe
-------------------------
Le rollout SVG inline (#6927) remplace les graphiques Plotly.js-CDN par du SVG
inline `text/html` qui rend partout. Le canon (ai-01, `svg-6927-canon.md`) pose
deux regles mecaniques pour qu'un notebook converti rende REELLEMENT :

  1. Le **helper** (`SvgChartHelper.cs` #6942, via son `Formatter.Register`) doit
     etre **charge dans l'exec** : c'est lui qui fait qu'un objet chart emet le
     `<svg>` (que la cellule l'affiche via `display(chart)` OU comme derniere
     expression). Si le `#load "SvgChartHelper.cs"` ne resout pas depuis le cwd
     reel du kernel (= le dossier du notebook a l'exec), le helper n'est pas
     charge et la cellule emet un **output vide** (`outputs: []`) alors meme
     qu'elle s'execute sans erreur (`execution_count` set).
     NB : le canon initial disait « derniere expression PAS display() » -- ai-01
     l'a CORRIGE (2026-07-17) : `display()` REND quand le helper est charge
     (preuve #6967 DecInfer-06 cell[32] `display(SvgChartHelper...)` capture le
     `<svg>`, 26 outputs) ; le vrai discriminant du blanc est **helper non
     charge**, pas display-vs-expression.
  2. no-cdn + no-comma sont **necessaires PAS suffisantes** : un output vide
     passe les deux detecteurs (`detect_svg_decimal_commas.py` #6959 n'a aucun
     SVG a verifier ; `detect_blank_figures.py` #6918 cible les PNG degenerees,
     pas les outputs text/html manquants). Resultat : **figure BLANCHE sur
     GitHub** alors que CI est verte, code execute, valeurs correctes ->
     invisible a la review de code et a la validation structurelle. Incident
     fondateur : PR #6963 (DecInfer-05, po-2023) -- 4 cellules
     `display(SvgChartHelper.Bar(...))` avec exec_count set mais `outputs: []`,
     0 SVG dans tout le notebook ; base main avait 5 outputs Plotly-CDN, head a
     0 chart = regression nette (Plotly-blanc -> rien du tout).

Portee cluster : tous les workers po-* convergent les notebooks Plotly-CDN vers
SvgChartHelper.cs (#6942) ou des builders inline. Une conversion dont le `#load`
du helper ne resout pas dans l'exec headless (helper absent du dossier du
notebook, path relatif casse, cross-family sans override de cwd) emet
silencieusement un output vide -> l'objectif explicite de la PR « render on
GitHub/nbviewer » est non atteint. Les 21 PRs soeurs du rollout #6927 sont a risque.

Ce que l'outil DETECTE (DETERMINISTE)
------------------------------------
Pour chaque cellule **code** d'un notebook, flagge si les 3 conditions sont
vraies SIMULTANEMENT :

  1. **`execution_count` est non-null** -- la cellule a reellement execute
     (exclut les cellules non-run, `outputs: []` legitime).
  2. **`outputs == []`** (vide, **pas** de sortie stream/error/display) -- la
     cellule a produit STRICTEMENT rien. Une cellule en erreur aurait un output
     `error` (probleme different, attrape par H.1) ; une cellule qui print a un
     output `stream`. Ici on cible le cas precis ou l'execution reussit
     (`execution_count` set) mais n'emet AUCUN output.
  3. **La cellule AFFICHE un chart SVG, ou le CONSTRUIT pour l'afficher** --
     elle a l'intention declaree de produire un graphique :
       - `display(SvgChartHelper.`  (canon helper #6942)
       - `display(HTML(`            (wrapper HTML inline, ex GT-3 #6961)
       - une **construction** (`new PlotSvg(...)`) ou un **appel**
         (`BuildScatterSvg(...)`, `ScatterSvg(...)`) d'un builder SVG inline
         (ex Infer-16 #6946, MGS-15 #6960) ;
       - un chart du **helper** construit dans la cellule et affiche sous un
         autre nom (`var chart = SvgChartHelper.Bar(v); display(chart);`), ou
         rendu par la **derniere expression** (`SvgChartHelper.Bar(v);`) : le
         canon pose qu'une derniere expression rend comme `display(chart)`
         (#6967), donc elle porte le meme blanc ;
       - un `display(...)` dans une cellule qui **mentionne** un builder SVG
         (repli prudent : il signale des cellules qui n'affichent pas de
         chart -- limite connue, mesuree, cf `TestLimiteKnownueDuRepli`).

     La combinaison (display-intention + execution reussie + zero output) est la
     **signature exacte** du blanc-sur-GitHub.

Pourquoi « affiche ou construit », et PAS « mentionne »
-------------------------------------------------------
Mentionner un builder SVG ne prouve **aucune** intention d'affichage. Une
cellule de preambule C# fait exactement cela (PR #35657, cell 4) :

    record PlotSvg(string Content);
    Formatter.Register<PlotSvg>((v, w) => w.Write(v.Content), "text/html");
    Formatter.SetPreferredMimeTypesFor(typeof(PlotSvg), "image/svg+xml");

Elle **declare** un type, l'**enregistre** dans le formatter et n'affiche
RIEN : le pattern « nom nu » la flaggait a tort (faux positif). La regle
appliquee distingue la **declaration** d'un type (mot-cle de type devant le
nom : `record`, `string`, ...) de la **construction** (`new PlotSvg(...)`) et de
l'**appel** (`BuildScatterSvg(...)`) -- seuls ces deux-la prouvent une
intention d'affichage. Un cast (`((PlotSvg)obj).Markup`) ou une inscription de
formatter (`Formatter.Register<PlotSvg>(...)`) ne comptent pas non plus : le
nom n'y est ni construit ni appele.

Ce qu'il NE corrige PAS
-----------------------
Il DETECTE, il ne CORRIGE PAS. La cause-racine d'un output vide = le **helper
n'est pas charge dans l'exec** (son `Formatter.Register` ne tourne pas, donc
l'objet chart n'a pas de formatteur `<svg>`). La correction = faire en sorte que
le `#load "SvgChartHelper.cs"` **resoute depuis le cwd reel du kernel** (= le
dossier du notebook a l'exec, cf lecon durable #6972) : soit le helper vit dans
le dossier du notebook, soit un `#load` relatif
(`#load "../<famille>/SvgChartHelper.cs"`), soit re-exec via ExecutePreprocessor
avec `resources.metadata.path` = dossier du helper ; puis **re-executer** le
kernel .NET -> `Formatter.Register` tourne -> l'output committee porte le `<svg>`
(QUE la cellule utilise `display(chart)` OU une derniere expression -- les deux
rendent, preuve #6967). Stop&Repair : on repare la cause et on re-execute, jamais
scrubber la sortie a la main (regle secrets-hygiene 6).

Known blind spots (hors scope par design)
-----------------------------------------
- **Cellule qui `display()` un chart et emet un output SANS svg** (ex un
  stream-only ou un display_data d'un autre type) : non couvert ici (rare ;
  l'echec canonique de #6927 est l'output totalement vide). Le cas "output
  present mais sans svg" est un defeau de logique applicative, pas un blanc
  de display.
- **Notebooks non-.NET** : les patterns (`SvgChartHelper`, `display(HTML(`,
  `ScatterSvg`) sont specifiques au rollout .NET/C# de #6927. Un notebook
  Python matplotlib n'utilise pas ces constructs (ses charts sont des PNG en
  `image/png`, couverts par `detect_blank_figures.py` #6918).
- **Detection base-vs-head** : cet outil scanne un notebook tel-committe (pas
  un diff). Une PR qui SUPPRIME intentionnellement une cellule chart n'est pas
  flaggee (la cellule n'existe plus). Le cas #6963 est detecte car les cellules
  existent toujours (videes de leur output, pas supprimees).

Usage
-----
    python detect_svg_empty_display.py NB.ipynb                 # un notebook
    python detect_svg_empty_display.py --family Probas          # une famille
    python detect_svg_empty_display.py                          # tous les notebooks
    python detect_svg_empty_display.py NB.ipynb --json          # sortie machine
    python detect_svg_empty_display.py NB.ipynb --check         # exit 1 si defauts (CI-ready)

Exit codes
----------
    0 -- aucun defaut (ou mode non --check)
    1 -- un ou plusieurs defauts (--check seulement)
    2 -- erreur (notebook illisible, famille introuvable)

Voir aussi
----------
- `detect_svg_decimal_commas.py` (#6959) -- l'AUTRE defeau de rendu SVG (virgule
  decimale fr-FR -> zigzag). Les deux detecteurs sont complementaires : celui-ci
  attrape le "chart absent", #6959 attrape le "chart present mais casse".
- `detect_blank_figures.py` (#3801/#6918) -- figures PNG degenerees (1x1, 70 o).
- `.github/workflows/svg-decimal-comma-gate.yml` (#6965) -- gate CI per-PR pour
  #6959 ; cet outil est destine a une gate soeur.
- ai-01 canon `svg-6927-canon.md` (points 1 et 2) -- la regle que cet outil
  encode mecaniquement.

Part of #3801 (EPIC SOTA axe-2) + See #6927 (SVG inline rollout).
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

# Pattern de DISPLAY de chart : la cellule a l'intention declaree de produire
# un graphique SVG inline (canon helper #6942, wrapper HTML inline, ou builders
# ScatterSvg/PlotSvg/BuildScatterSvg utilises par Infer-16/MGS-15).
#
# Le point dur : un builder SVG **mentionne** ne vaut pas intention d'affichage.
# Seuls la CONSTRUCTION (`new PlotSvg(...)`) et l'APPEL (`BuildScatterSvg(...)`)
# la prouvent -- une DECLARATION de type (`record PlotSvg(string Content);`),
# une inscription de formatter (`Formatter.Register<PlotSvg>(...)`) ou un cast
# (`((PlotSvg)obj).Markup`) n'affichent rien (faux positif #35657).

_SVG_BUILDER_NAMES = ("PlotSvg", "ScatterSvg", "BuildScatterSvg")

# Recherche d'un builder SVG : meme reconnaissance de NOM que l'ancien pattern
# « nom nu » (sous-chaine, sans frontiere de mot) -- le depot porte des
# variantes (`PlotSvgFiabilite`, `ScatterSvgFiabilite`, ...) qui doivent rester
# couvertes. C'est la detection DECLARATION/CONSTRUCTION/APPEL qui decide
# ensuite, pas le nom.
_BUILDER_RE = re.compile(
    "|".join(_SVG_BUILDER_NAMES),
    re.IGNORECASE,
)

# Appel d'affichage : `display(...)`, `Display(...)`, `DisplayAs(...)`.
_DISPLAY_CALL_RE = re.compile(r"\b(?:display|displayas)\s*\(", re.IGNORECASE)

# Chart du HELPER construit sous un autre nom : `var chart = SvgChartHelper.Bar(v);`
_HELPER_ASSIGN_RE = re.compile(
    r"(?P<var>[A-Za-z_][A-Za-z0-9_]*)\s*=\s*SvgChartHelper\s*\.",
    re.IGNORECASE,
)

# Chart du HELPER en DERNIERE EXPRESSION de la cellule : `SvgChartHelper.Bar(v);`
_HELPER_LAST_RE = re.compile(
    r"^\s*SvgChartHelper\s*\.\s*[A-Za-z_][A-Za-z0-9_]*\s*\(",
    re.IGNORECASE,
)

# Mots-cles C# qui introduisent un TYPE : places devant un nom de builder, ils
# signifient DECLARATION (ni construction, ni appel).
_TYPE_KEYWORDS = frozenset({
    "bool", "byte", "char", "class", "decimal", "delegate", "double", "dynamic",
    "enum", "float", "interface", "int", "long", "object", "record", "short",
    "string", "struct", "task", "valuetask", "var", "void",
})

# Dernier mot d'un fragment de source (vide si le fragment ne finit pas par un mot).
_LAST_WORD_RE = re.compile(r"([A-Za-z_][A-Za-z0-9_]*)\s*$")


def _neutralize(src: str) -> str:
    """Remplace commentaires et litteraux de chaine par des espaces.

    La longueur est conservee (offsets preserves) : le code restant ne contient
    plus ni commentaire ni contenu de chaine, donc ni `display(` ecrit dans un
    commentaire, ni `PlotSvg(` ecrit dans une chaine de texte.

    Les deux langages du depot sont couverts : C# (commentaires `//` et
    `/* */`, chaines "..." et '...') et Python (commentaire `#`, chaines
    triple-quotes). Une apostrophe non fermee s'arrete a la fin de ligne
    (elle ouvre souvent un commentaire francais : `// l'image`) au lieu
    d'avaler le reste de la cellule.
    """
    out = list(src)

    def _blank(debut: int, fin: int) -> None:
        for k in range(debut, min(fin, n)):
            if src[k] != "\n":
                out[k] = " "

    i, n = 0, len(src)
    while i < n:
        ch = src[i]
        if ch == "/" and src.startswith("//", i):          # commentaire de ligne C#
            j = src.find("\n", i)
            j = n if j == -1 else j
            _blank(i, j)
            i = j
        elif ch == "#":                                    # commentaire de ligne Python
            j = src.find("\n", i)
            j = n if j == -1 else j
            _blank(i, j)
            i = j
        elif ch == "/" and src.startswith("/*", i):        # commentaire de bloc C#
            j = src.find("*/", i + 2)
            j = n if j == -1 else j + 2
            _blank(i, j)
            i = j
        elif src.startswith('"""', i) or src.startswith("'''", i):   # chaine triple
            delim = src[i:i + 3]
            j = src.find(delim, i + 3)
            j = n if j == -1 else j + 3
            _blank(i, j)
            i = j
        elif ch == '"' or ch == "'":                       # chaine simple / caractere
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                    continue
                if src[j] == ch:
                    j += 1
                    break
                if src[j] == "\n" and ch == "'":
                    break                                  # apostrophe non fermee
                j += 1
            _blank(i, j)
            i = j
        else:
            i += 1
    return "".join(out)


def _last_word(text: str) -> str:
    """Dernier mot d'un fragment de source ("" si le fragment n'en finit pas par un)."""
    m = _LAST_WORD_RE.search(text)
    return m.group(1) if m else ""


def _is_declaration(prev_word: str, prev_char: str) -> bool:
    """True si l'occurrence est une DECLARATION de type, pas une construction/appel."""
    if not prev_word:
        return False
    if prev_word.lower() in _TYPE_KEYWORDS:
        return True
    if prev_char == ".":
        return False  # appel de membre : Type.Method(...)
    return prev_word[0].isupper()  # type personnalise : MyType Builder(...)


def _builder_construction(code: str) -> str:
    """Nom du builder SVG CONSTRUIT ou APPELE dans `code` ("" sinon).

    Une occurrence est retenue si elle est :
      - une construction : precedee du mot-cle `new` (`new PlotSvg(...)`) ;
      - un appel : le nom est suivi de `(` ET n'est pas une declaration.
    """
    for m in _BUILDER_RE.finditer(code):
        name = m.group(0)
        start, end = m.span()
        before = code[:start].rstrip()
        prev_word = _last_word(before)
        if prev_word.lower() == "new":
            return name
        if not code[end:].lstrip().startswith("("):
            continue  # type mentionne mais ni construit ni appele
        if _is_declaration(prev_word, before[-1:] or " "):
            continue
        return name
    return ""


def _display_arguments(code: str) -> list[str]:
    """Arguments de chaque appel `display(...)` / `DisplayAs(...)`.

    Le source est deja neutralise (commentaires et chaines vides) : les
    parenthetes imbriquees sont comptees, l'argument est le texte entre la
    parenthese ouvrante et sa fermeture.
    """
    args: list[str] = []
    for m in _DISPLAY_CALL_RE.finditer(code):
        i = m.end()  # juste apres la parenthese ouvrante
        depth = 1
        j = i
        while j < len(code) and depth:
            if code[j] == "(":
                depth += 1
            elif code[j] == ")":
                depth -= 1
            j += 1
        args.append(code[i:j - 1] if depth == 0 else code[i:])
    return args


def _helper_chart_intent(code: str) -> str | None:
    """Chart du HELPER construit dans la cellule et Affiche (canon #6942).

    Deux formes que la reconnaissance des builders ne voit pas :

      - le chart est construit puis affiche **sous un autre nom**
        (`var chart = SvgChartHelper.Bar(v); display(chart);`) : le nom affiche
        n'est pas celui du chart ;
      - le chart est la **derniere expression** de la cellule
        (`SvgChartHelper.Bar(v);`) : le canon pose qu'une derniere expression
        rend comme `display(chart)` (#6967), donc elle porte le meme blanc.

    Les deux formes passent sous les patterns d'affichage directs : le nom
    `SvgChartHelper` n'est suivi d'aucun `display(` dans la meme cellule.
    """
    helper_vars = {m.group("var") for m in _HELPER_ASSIGN_RE.finditer(code)}
    if helper_vars:
        for arg in _display_arguments(code):
            for var in helper_vars:
                if re.search(rf"\b{re.escape(var)}\b", arg):
                    return "display(<chart SVG du helper>)"
    lines = [ln for ln in code.splitlines() if ln.strip()]
    if lines and _HELPER_LAST_RE.match(lines[-1]):
        return "SvgChartHelper.<chart> (derniere expression)"
    return None


def _chart_display_intent(src: str) -> str | None:
    """Pattern d'affichage de chart detecte dans la cellule (None sinon).

    Renvoie le nom lisible du pattern (pour le rapport) ou None si la cellule
    n'a pas d'intention declaree d'afficher un chart SVG.
    """
    code = _neutralize(src)
    if re.search(r"display\s*\(\s*SvgChartHelper\.", code, re.IGNORECASE):
        return "display(SvgChartHelper.<chart>)"
    if re.search(r"display\s*\(\s*HTML\s*\(", code, re.IGNORECASE):
        return "display(HTML(<svg>))"
    builder = _builder_construction(code)
    if builder:
        return f"{builder} builder"
    helper = _helper_chart_intent(code)
    if helper:
        return helper
    if _DISPLAY_CALL_RE.search(code) and _BUILDER_RE.search(src):
        # display(...) dans une cellule qui parle d'un builder SVG.
        return "display(<chart SVG>)"
    return None

# Un bloc <svg ...> dans un output (preuve qu'un chart a bien ete emis).
_SVG_RE = re.compile(r"<svg\b", re.IGNORECASE)


def _cell_source(cell: dict) -> str:
    src = cell.get("source", "")
    if isinstance(src, list):
        return "".join(src)
    return str(src)


def _output_has_svg(outputs: list) -> bool:
    """True si un des outputs porte un <svg> dans text/html ou image/svg+xml."""
    for out in outputs:
        if not isinstance(out, dict):
            continue
        data = out.get("data", {})
        if not isinstance(data, dict):
            continue
        for payload in data.values():
            txt = "".join(payload) if isinstance(payload, list) else str(payload)
            if _SVG_RE.search(txt):
                return True
    return False


def detect_cell(cell: dict) -> bool:
    """True si la cellule code porte le signature blanc-sur-GitHub.

    3 conditions co-necessaires :
      1. execution_count non-null (cellule rellement executee)
      2. outputs == [] (strictement vide -- pas d'erreur, pas de stream)
      3. la cellule AFFICHE un chart SVG, ou le CONSTRUIT pour l'afficher
         (intention declaree -- voir `_chart_display_intent`)
    """
    if cell.get("cell_type") != "code":
        return False
    if cell.get("execution_count") is None:  # pas executee -> outputs=[] legit
        return False
    outputs = cell.get("outputs", [])
    if outputs:  # a un output (erreur/stream/display) -> pas le blanc cible
        return False
    if _output_has_svg(outputs):  # defensive (vide -> toujours False)
        return False
    return _chart_display_intent(_cell_source(cell)) is not None


def detect_cell_detail(cell: dict) -> dict | None:
    """Return a detail dict if the cell is flagged, else None (for reporting)."""
    if not detect_cell(cell):
        return None
    return {
        "exec_count": cell.get("execution_count"),
        "source_excerpt": _cell_source(cell)[:120].replace("\n", " "),
        "matched_pattern": _matched_pattern(_cell_source(cell)),
    }


def _matched_pattern(src: str) -> str:
    """Human-readable name of the chart-display pattern matched."""
    return _chart_display_intent(src) or "chart-display"


def scan_notebook(path: Path) -> dict:
    """Return a result dict for one notebook: path, kernel, hits[], error."""
    try:
        with open(path, encoding="utf-8") as f:
            nb = json.load(f)
    except (OSError, json.JSONDecodeError) as exc:
        return {"path": str(path), "error": str(exc), "hits": []}
    hits = []
    for ci, cell in enumerate(nb.get("cells", [])):
        detail = detect_cell_detail(cell)
        if detail:
            hits.append({"cell_index": ci, **detail})
    kernel = nb.get("metadata", {}).get("kernelspec", {}).get("name", "?")
    return {"path": str(path), "kernel": kernel, "hits": hits, "error": None}


# Marcheur + SKIP_DIRS canonique centralises dans notebook_walk (#8650).
from notebook_walk import SKIP_DIRS, _OUTPUT_SUFFIX, iter_notebooks  # noqa: E402


def _should_skip(rel: Path) -> bool:
    if any(part in SKIP_DIRS for part in rel.parts):
        return True
    return rel.name.endswith(_OUTPUT_SUFFIX)


def _iter_notebooks(root: Path, family: str | None):
    # Delegue au marcheur partage : SKIP_DIRS canonique + filtre git tracked_only.
    yield from iter_notebooks(root / "MyIA.AI.Notebooks", family=family)


def _human_report(results: list[dict]) -> str:
    total_hits = sum(len(r["hits"]) for r in results)
    affected = [r for r in results if r["hits"]]
    errored = [r for r in results if r.get("error")]
    lines = [
        f"Notebooks scanned    : {len(results)}",
        f"Empty-display defects : {total_hits}",
        f"Affected notebooks   : {len(affected)}",
        "",
    ]
    if not affected:
        lines.append(
            "No empty-display defects detected (display(chart) cell with empty output)."
        )
        if errored:
            lines.append("")
            lines.append(f"NOTE: {len(errored)} notebook(s) unreadable (see --json for details).")
        return "\n".join(lines)
    for r in affected:
        short = r["path"].split("MyIA.AI.Notebooks")[-1].lstrip("\\/")
        lines.append(f"## {short}  [{r['kernel']}]")
        for h in r["hits"]:
            lines.append(
                f"  - cell [{h['cell_index']}] exec_count={h['exec_count']} "
                f"outputs=[] {h['matched_pattern']} : {h['source_excerpt']!r}"
            )
        lines.append("")
    lines.append(
        "FIX: the empty output means the helper's `Formatter.Register` did NOT run in "
        "the exec -- the `#load \"SvgChartHelper.cs\"` did not resolve from the kernel's "
        "real cwd (notebook dir at exec time). Make the `#load` resolve (helper in the "
        "notebook dir, OR relative `#load \"../<family>/SvgChartHelper.cs\"`, OR re-exec "
        "via ExecutePreprocessor with `resources.metadata.path` = helper dir), then "
        "re-execute the .NET kernel. `display(chart)` AND last-expression BOTH render "
        "once the helper is loaded (proof #6967) -- the discriminator is helper-load, "
        "NOT display-vs-expression (ai-01 canon `svg-6927-canon.md` corrected 2026-07-17). "
        "Stop&Repair: fix cause + re-execute, never scrub the output by hand "
        "(secrets-hygiene rule 6)."
    )
    return "\n".join(lines)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description=__doc__.split("\n\n")[0],
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("notebook", nargs="?", help="Notebook to scan (default: all pedagogical)")
    parser.add_argument("--family", help="Top-level family under MyIA.AI.Notebooks/ (e.g. Probas)")
    parser.add_argument("--root", default=".", help="Repo root (default: cwd)")
    parser.add_argument("--json", action="store_true", help="Machine-readable JSON output")
    parser.add_argument("--check", action="store_true", help="Exit 1 if any empty-display defect (CI-ready)")
    args = parser.parse_args(argv)

    root = Path(args.root).resolve()
    if args.notebook:
        paths = [Path(args.notebook)]
        if not paths[0].is_absolute():
            paths[0] = root / paths[0]
        if not paths[0].exists():
            print(f"error: notebook not found: {paths[0]}", file=sys.stderr)
            return 2
    else:
        paths = list(_iter_notebooks(root, args.family))
        if args.family and not paths:
            print(f"error: family not found: {args.family}", file=sys.stderr)
            return 2

    results = [scan_notebook(p) for p in paths]
    total_hits = sum(len(r["hits"]) for r in results)

    if args.json:
        payload = {"notebooks_scanned": len(results), "total_hits": total_hits, "results": results}
        print(json.dumps(payload, ensure_ascii=False, indent=2))
    else:
        print(_human_report(results))

    if args.check and total_hits > 0:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
