#!/usr/bin/env python3
"""Ratchet prose<->sorties : tout nombre de mesure cite dans la prose de lecture
doit exister dans les sorties commitees du meme carnet.

Origine : issue #27231 (réserve 1 de la review NanoClaw sur PR #27206). La prose
de lecture d'ICT-38 citait les valeurs d'un run antérieur non commite (0.0742 /
0.0625 / 0.1953) alors que la sortie commitee rendait d'autres mesures (0.0859 /
0.0547 / 0.2109) -- un decalage invisible a toutes les gardes existantes : le
contenu existe, la sortie existe, seule la CORRESPONDANCE entre les deux manque.

Classe de defaut mesuree et distincte des organes voisins :
- ``check_prose_quantitative_claims.py`` cible les COMPTEURS d'artefacts du depot
  (« 140 lignes », « 47 carnets ») ; ici ce sont les VALEURS DE MESURE citees.
- ``check_output_collapse.py`` / ``check_source_collapse.py`` mesurent la perte de
  volume de sortie ou de source ; ici le volume est intact, c'est l'alignement
  numerique qui derive.

Perimetre (v1, calibre sur ICT-35 + ICT-38 pre/post #27206) :
- Cellules markdown de LECTURE : cellule dont l'entete (`#...`) matche un marqueur
  d'interpretation (Lecture, Interpretation, Ce que, A retenir, Bilan, Conclusion),
  plus les cellules markdown sans entete qui la suivent immediatement (prose de
  continuation du meme bloc de lecture).
- Seuls les nombres a >= 3 decimales sont verifies : une valeur a 3+ decimales est
  une mesure copiee, pas un calcul de tete. Les seuils (>= 0,5), rapports
  (« 2,5 fois »), arrondis de narration (0,33) et compteurs restent hors champ
  (mesure : seuls les 4-decimales d'ICT-38 portaient le defaut).
- Exemptions documentees, chacune issue d'un cas mesure du jeu de reference :
  * derivee fractionnaire inline « 1/16 = 0.0625 » (ICT-38 post-fix) : la prose
    porte elle-meme la preuve du calcul ;
  * nombres entre backticks : identifiants de code / parametres, pas des mesures ;
  * annees 1900-2100 ;
  * identifiant arXiv NU (« arXiv 2511.07312 », « arXiv:1512.06808 ») : le token
    YYMM.NNNNN est bibliographique, pas une mesure (mesure du stock le 25/11 :
    151 des 850 findings de cette seule classe). Les bornes de la regex gardent
    dans le champ une mesure de forme voisine (« 1234.5678 » : le mois 34
    n'existe pas) ;
  * SANS exemption, et c'est deliberé : la valeur d'une version ANTERIEURE du
    meme carnet, et la largeur DERIVEE de deux bornes d'intervalle -- bloc
    « Deux classes » ci-dessous, fixtures 19 et 20 du self-test.
- Rapport : encodage tolerant (« errors=replace »). Une console cp1252 tuait le
  balayage en cours d'impression (mesure : le « ∈ » d'une prose de
  Coalition-02), donc l'organe se taisait au milieu de son propre rapport.
- Correspondance numerique (pas sous-chaine) : Decimal en egalite exacte, OU
  arrondi/troncature d'un nombre de sortie PLUS precis a la precision de la
  citation (« 0.0859 » correspond a une sortie « 0.0859375 » ; « 1,000 » a
  « 1.0000 »). Les sorties lues : stream + text/plain + text/markdown + text/html
  de toutes les cellules code.

Modes :
- positionnel ``base``      : ratchet PR -- carnets .ipynb changes sous
                              MyIA.AI.Notebooks, citations dont la ligne source
                              n'existe pas dans la version base ; findings => exit 1.
- ``--all``                 : balayage complet, rapport seul, TOUJOURS exit 0
                              (advisory par construction, tient le sweep cron).
- ``--notebook PATH``       : un carnet, findings => exit 1 (calibration, tests).
- ``--self-test``           : fixtures embarquees (pre-controle, avant tout argv).
- ``--json``                : sortie machine.

Statut : garde ADVISORY de la voie rapide (fast_lane_registry, blocking=False),
enregistree sous « Prose-numbers vs outputs ratchet (base vs PR, advisory) » --
voie WARN tracee par #8053/#15901 : un detecteur neuf commence advisory, la
promotion suit la fournee de remediation (plan Q162 d dans le body de la PR).
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

# La LECTURE des carnets (nombres, citations, spans gouvernes) vit dans
# `prose_output_scan.py`, module PUR : ni reseau, ni disque, ni horloge, ni
# journal. L'organe garde la lecture des fichiers, le rapport et les effets.
# Les noms ci-dessous sont RE-EXPORTES : la surface publique de l'organe ne
# bouge pas, un consommateur ne doit pas savoir ou vit la lecture.
from prose_output_scan import (
    Finding,
    NotebookResult,
    NumToken,
    analyze_notebook,
    citation_matches,
    extract_numbers,
    lecture_cells,
    output_numbers,
)

REPO_ROOT = Path(__file__).resolve().parents[2]


# --- Entrees : carnets + git --------------------------------------------------


def _load_notebook(path: Path) -> dict | None:
    try:
        with open(path, encoding="utf-8") as fh:
            return json.load(fh)
    except (OSError, json.JSONDecodeError) as exc:
        print(f"WARN: {path}: illisible ({exc})", file=sys.stderr)
        return None


def _git(args: list[str], cwd: Path) -> str:
    import subprocess

    proc = subprocess.run(
        ["git", "-c", "core.quotePath=false", "-C", str(cwd), *args], capture_output=True, text=True,
        encoding="utf-8", errors="replace",
    )
    if proc.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {proc.stderr.strip()}")
    return proc.stdout


def _changed_notebooks(base: str, cwd: Path) -> list[str]:
    out = _git(["diff", "--name-only", base, "--", "MyIA.AI.Notebooks"], cwd)
    return [p for p in out.splitlines() if p.endswith(".ipynb")]


def _base_lines(base: str, rel: str, cwd: Path) -> set[str]:
    """Lignes sources des cellules markdown de la version base (ratchet ligne)."""
    try:
        raw = _git(["show", f"{base}:{rel}"], cwd)
    except RuntimeError:
        return set()
    try:
        nb = json.loads(raw)
    except json.JSONDecodeError:
        return set()
    lines: set[str] = set()
    for cell in nb.get("cells", []):
        if cell.get("cell_type") == "markdown":
            lines.update(l.strip() for l in cell.get("source", []))
    return lines


def scan_all(root: Path) -> list[NotebookResult]:
    results = []
    for path in sorted(root.glob("MyIA.AI.Notebooks/**/*.ipynb")):
        nb = _load_notebook(path)
        if nb is not None:
            results.append(analyze_notebook(nb, path.relative_to(root).as_posix()))
    return results


def scan_diff(base: str, root: Path) -> list[NotebookResult]:
    results = []
    for rel in _changed_notebooks(base, root):
        path = root / rel
        if not path.exists():
            continue
        nb = _load_notebook(path)
        if nb is None:
            continue
        result = analyze_notebook(nb, rel)
        base_lines = _base_lines(base, rel, root)
        # Ratchet : seules les lignes de prose NOUVELLES (absentes de la base)
        # sont re-litigees ; la prose pre-existante releve du sweep --all.
        result.findings = [
            f for f in result.findings if f.line.strip() not in base_lines
        ]
        results.append(result)
    return results


def scan_notebook(path: Path, root: Path) -> NotebookResult:
    nb = _load_notebook(path)
    if nb is None:
        raise SystemExit(f"illisible : {path}")
    return analyze_notebook(nb, path.resolve().relative_to(root).as_posix())


# --- Rapport -------------------------------------------------------------------


def _print_report(results: list[NotebookResult], as_json: bool) -> int:
    findings = [f for r in results for f in r.findings]
    checked = sum(r.citations_checked for r in results)
    if as_json:
        print(json.dumps({
            "status": "OK" if not findings else "MISMATCH",
            "notebooks_scanned": len(results),
            "citations_checked": checked,
            "findings_count": len(findings),
            "findings": [{
                "file": f.file, "cell": f.cell_index, "line": f.line_no,
                "value": f.value, "nearest_output": f.nearest,
                "context": f.line[:160],
            } for f in findings],
        }, ensure_ascii=False, indent=2))
    else:
        for f in findings:
            near = f" (plus proche en sortie : {f.nearest})" if f.nearest else ""
            print(
                f"MISMATCH {f.file} cell {f.cell_index} ligne {f.line_no} : "
                f"valeur citee {f.value} absente des sorties{near}"
            )
            print(f"    > {f.line[:160]}")
        print(
            f"prose_num_targets: {findings and len(findings) or 0} | "
            f"notebooks_scanned: {len(results)} | citations_checked: {checked}"
        )
    return 1 if findings else 0


# --- Self-test (pre-controle) ---------------------------------------------------


def self_test() -> int:
    def nb(md_cells: list[str], outputs: list[str]) -> dict:
        return {
            "cells": [
                *[{"cell_type": "markdown", "source": [c]} for c in md_cells],
                {"cell_type": "code", "source": ["x = 1"], "outputs": [
                    {"output_type": "stream", "text": [o]} for o in outputs
                ]},
            ]
        }

    def citations(result: NotebookResult) -> list[str]:
        return [f.value for f in result.findings]

    failures = []

    # 1. Detection du defaut fondateur : cite 0.0742, la sortie rend 0.0859.
    r = analyze_notebook(
        nb(["## Lecture -- resultat : 0.0742 contre 0.1953"],
           ["suivi du donneur : 0.0859\nsham : 0.2109"]),
        "t.ipynb",
    )
    if sorted(citations(r)) != ["0.0742", "0.1953"]:
        failures.append(f"detection attendue [0.0742, 0.1953], rendue {citations(r)}")

    # 2. FP zero post-fix : valeurs re-alignees toutes presentes.
    r = analyze_notebook(
        nb(["## Lecture -- resultat : 0.0859 contre 0.2109"],
           ["suivi du donneur : 0.0859\nsham : 0.2109"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"FP post-fix : {citations(r)}")

    # 3. Normalisation francaise + egalite numerique 1,000 == 1.0000.
    r = analyze_notebook(
        nb(["### Lecture du resultat : exactitude 1,000, reste 0,2109"],
           ["accuracy: 1.0000\nsham: 0.2109"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"normalisation FR : {citations(r)}")

    # 4. Arrondi/troncature : 0.0859 correspond a 0.0859375.
    r = analyze_notebook(
        nb(["### Interprétation : effet a 0.0859"],
           ["follow_donor : 0.0859375"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"arrondi : {citations(r)}")

    # 5. Derivee fractionnaire inline : 1/16 = 0.0625 exempt (cas ICT-38 post-fix).
    r = analyze_notebook(
        nb(["## Lecture : colle a 0.0547, au hasard par valeur (1/16 = 0.0625)"],
           ["random_target : 0.0547"]),
        "t.ipynb",
    )
    if "0.0625" in citations(r):
        failures.append(f"derivee fractionnaire non exempee : {citations(r)}")

    # 6. Porte de precision : seuils, rapports et arrondis de narration exemptes.
    r = analyze_notebook(
        nb(["## Bilan : effet >= 0,5, ecart >= 0,25, soit 2,5 fois ; "
            "l'ancien banc donnait 0,33"],
           ["x : 0.2109"]),
        "t.ipynb",
    )
    if r.citations_checked != 0:
        failures.append(f"porte precision : {r.citations_checked} citations verifiees")

    # 7. Backticks : identifiant de code, pas une mesure.
    r = analyze_notebook(
        nb(["## Conclusion : le seuil `0.7500` du papier interne"],
           ["x : 0.2109"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"backticks non exemptes : {citations(r)}")

    # 8. Perimetre : commentaires de cellule code hors champ (pas de la prose).
    r = analyze_notebook(
        nb(["## Lecture : valeur 0.2109 confirmee"],
           ["# ancienne valeur 0.0742\nx : 0.2109"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"perimetre code : {citations(r)}")

    # 9. Continuation sans entete apres une entete de lecture.
    r = analyze_notebook(
        nb(["## Lecture", "prose de continuation citant 0.0742"],
           ["x : 0.0859"]),
        "t.ipynb",
    )
    if citations(r) != ["0.0742"]:
        failures.append(f"continuation : {citations(r)}")

    # 10. Annees et compteurs exemptes.
    r = analyze_notebook(
        nb(["## Bilan : depuis 2019, 47 carnets, exactitude 0.9999"],
           ["acc: 0.9999"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"annees/compteurs : {citations(r)}")

    # 11. Exemption « valeur citee » bornee au nombre gouverne (sonde Hermes
    # #27233, faux negatif 1) : le mot-cle bibliographique n'exempte PAS la
    # ligne entiere — seule la valeur qu'il gouverne est exemptee, la
    # reprise de 0.0742 comme « notre lecture » reste verifiee.
    r = analyze_notebook(
        nb(["## Lecture : l'article rapporte 0.0742, notre run rend 0.0859 "
            "et 0.0742 reste notre lecture"],
           ["suivi du donneur : 0.0859"]),
        "t.ipynb",
    )
    if sorted(citations(r)) != ["0.0742"] or r.citations_checked != 2:
        failures.append(
            f"exemption citee bornee : {citations(r)} / checked={r.citations_checked}"
        )

    # 12. Spans et positions sur la MEME chaine normalisee (sonde Hermes
    # #27233, faux negatif 2) : les separateurs de milliers NBSP ne font
    # plus glisser la position de 0.0742 dans le span du lien.
    nbsp = " "
    r = analyze_notebook(
        nb(["## Bilan : total 1" + nbsp + "000 et 2" + nbsp + "500 unites, "
            "[ref](https://arxiv.org/abs/2202.05822) 0.0742 tire"],
           ["suivi : 0.0859"]),
        "t.ipynb",
    )
    if citations(r) != ["0.0742"]:
        failures.append(f"spans normalises : {citations(r)}")

    # 13. Sorties HTML riches (.NET Interactive) : la valeur ancre vit dans
    # data.text/html (<pre>0.8785</pre>) -- le pool doit la lire (ML-04 C#,
    # sonde #27233 : 0,878 / 0,894 faux positifs tant que le HTML etait muet).
    def nb_html(md_cells: list[str], html: str) -> dict:
        return {
            "cells": [
                *[{"cell_type": "markdown", "source": [c]} for c in md_cells],
                {"cell_type": "code", "source": ["x = 1"], "outputs": [
                    {"output_type": "display_data",
                     "data": {"text/html": [html]}},
                ]},
            ]
        }

    r = analyze_notebook(
        nb_html(
            ["### Lecture : R2 de 0,878 a 0,894 d'un fold a l'autre"],
            '<table><tr><td>RSquared</td><td><div class="dni-plaintext">'
            "<pre>0.8785</pre></div></td></tr><tr><td>RSquared</td>"
            '<td><div class="dni-plaintext"><pre>0.8944</pre></div></td></tr></table>',
        ),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"HTML muet : {citations(r)}")

    # 14. Controle : une valeur absente du HTML reste un finding.
    r = analyze_notebook(
        nb_html(
            ["### Lecture : R2 de 0,912 sur ce fold"],
            '<table><tr><td>RSquared</td><td><div class="dni-plaintext">'
            "<pre>0.8785</pre></div></td></tr></table>",
        ),
        "t.ipynb",
    )
    if citations(r) != ["0,912"]:
        failures.append(f"controle HTML : {citations(r)}")

    # 15. Controle nombres INVISIBLES (reserve ai-01, fournee 8 ML-04) : un
    # nombre qui ne vit que dans un bloc <style> ou <script> n'est pas rendu
    # au lecteur -- il ne peut pas ancrer la citation. Temoin exact de la
    # reserve : une sortie HTML dont le seul 0.912 est dans le style.
    r = analyze_notebook(
        nb_html(
            ["### Lecture : R2 de 0,912 sur ce fold"],
            '<style>.dial { value: 0.912 }</style>'
            '<table><tr><td>RSquared</td><td><div class="dni-plaintext">'
            "<pre>0.8785</pre></div></td></tr></table>",
        ),
        "t.ipynb",
    )
    if citations(r) != ["0,912"]:
        failures.append(f"controle style invisible : {citations(r)}")

    # Variante <script> : meme temoin, bloc script multi-ligne.
    r = analyze_notebook(
        nb_html(
            ["### Lecture : R2 de 0,912 sur ce fold"],
            '<script type="text/javascript">\nvar dial = { value: 0.912 };\n'
            "</script>"
            '<table><tr><td>RSquared</td><td><div class="dni-plaintext">'
            "<pre>0.8785</pre></div></td></tr></table>",
        ),
        "t.ipynb",
    )
    if citations(r) != ["0,912"]:
        failures.append(f"controle script invisible : {citations(r)}")

    # 16. DOI en texte nu : le token entier est un identifiant, pas une mesure
    # (QC-Py-08 cellule 71, fountee 2 plan Q162 d). Les fragments 10.1111 et
    # 6261.1952 du token sont exemptes ; la mesure voisine 0.3189, absente des
    # sorties, reste signalee.
    r = analyze_notebook(
        nb(["## A retenir : cf. Markowitz (1952), DOI 10.1111/j.1540-6261.1952.tb01525.x, "
            "Sharpe mesure 0.3189"],
           ["sharpe: 0.3201"]),
        "t.ipynb",
    )
    if citations(r) != ["0.3189"]:
        failures.append(f"doi nu non exemptes : {citations(r)}")

    # 17. Semantique ± : « ±0.002 pres » correspond a la sortie signee
    # « +-0.002 pres » (2.11-Regularisation, sweep #27233).
    r = analyze_notebook(
        nb(["### Lecture : ElasticNet suit LASSO a ±0.002 pres"],
           ["elasticnet suit lasso a +-0.002 pres"]),
        "t.ipynb",
    )
    if citations(r):
        failures.append(f"semantique ± : {citations(r)}")

    # 18. Controle : magnitude FAUSSE reste un finding (« ±0.003 » vs -0.002).
    r = analyze_notebook(
        nb(["### Lecture : ElasticNet suit LASSO a ±0.003 pres"],
           ["elasticnet suit lasso a +-0.002 pres"]),
        "t.ipynb",
    )
    if citations(r) != ["0.003"]:
        failures.append(f"controle ± fausse magnitude : {citations(r)}")

    # 19. Classe 1 (#28523, ICT-35) : la mesure d'une version ANTERIEURE du
    # meme carnet. Vraie et attestee au ledger, mais absente des sorties
    # commitees -- donc signalee. Aucun mot-cle ne l'exempte : la valeur se
    # declare entre backticks (voie appliquee sur ICT-35) ou se re-ancre.
    r = analyze_notebook(
        nb(["## Lecture 3 : le F1 de la version a 6 groupes H etait 0.217"],
           ["F1 (12 groupes H) : 0.482"]),
        "t.ipynb",
    )
    if citations(r) != ["0.217"]:
        failures.append(f"classe 1 (version anterieure) : {citations(r)}")

    # 20. Classe 2 (#28523, ICT-35) : largeur DERIVEE de deux bornes. Les
    # bornes sont dans les sorties (pool), la largeur nulle part : 0.810 est
    # 0.588 - (-0.222). Signalee, et le remede est de citer les deux bornes --
    # exempter toute difference de deux sorties viderait la garde.
    r = analyze_notebook(
        nb(["## Lecture 5 : largeur 0.810 pour l'intervalle [-0.222, 0.588]"],
           ["borne basse : -0.222\nborne haute : 0.588"]),
        "t.ipynb",
    )
    if citations(r) != ["0.810"]:
        failures.append(f"classe 2 (largeur derivee) : {citations(r)}")

    # 21. Identifiant arXiv NU : le token YYMM.NNNNN est un identifiant, pas
    # une mesure (stock du 25/11 : 156 des 863 findings de cette seule classe,
    # mesuré sur GameTheory-13h, Coalition-02). La mesure voisine 0.5556,
    # absente des sorties, reste signalee.
    r = analyze_notebook(
        nb(["## A retenir : Ataraxos (arXiv 2511.07312) tient un F1 de 0.5556"],
           ["F1 : 0.4872"]),
        "t.ipynb",
    )
    if citations(r) != ["0.5556"]:
        failures.append(f"arXiv nu non exempte : {citations(r)}")

    # 22. Controle : une mesure a 4 decimales n'est PAS un identifiant arXiv
    # (le mois 34 n'existe pas) -- elle reste verifiee.
    r = analyze_notebook(
        nb(["## Lecture : le rapport vaut 1234.5678 sur ce fold"],
           ["rapport : 1233.9001"]),
        "t.ipynb",
    )
    if citations(r) != ["1234.5678"]:
        failures.append(f"controle arXiv (mesure 4 decimales) : {citations(r)}")

    if failures:
        for f in failures:
            print(f"SELFTEST FAIL: {f}")
        return 1
    print("selftest: OK (22 fixtures)")
    return 0


# --- CLI -------------------------------------------------------------------------


def main(argv: list[str] | None = None) -> int:
    # Console Windows en cp1252 : le contexte d'un finding peut porter un
    # caractere hors cp1252 (mesure : le « ∈ » de « T ∈ [10, 80] » sur
    # Coalition-02-Assistance-Games tuait le rapport par UnicodeEncodeError au
    # milieu du balayage -- l'organe se taisait en cours de sortie, ce qui est
    # exactement le piege qu'il est cense denoncer). « replace » garde le
    # rapport lisible ; la CI est en utf-8 et ne voit aucune difference.
    try:
        sys.stdout.reconfigure(errors="replace")
    except (AttributeError, ValueError, OSError):
        pass
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "base", nargs="?",
        help="ref de base du ratchet PR (carnets changes, lignes nouvelles)",
    )
    parser.add_argument("--all", action="store_true", help="balayage complet (exit 0)")
    parser.add_argument("--notebook", help="un seul carnet (findings => exit 1)")
    parser.add_argument("--self-test", action="store_true", help="fixtures embarquees")
    parser.add_argument("--json", action="store_true", help="sortie machine")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    root = REPO_ROOT
    if args.all:
        results = scan_all(root)
        rc = _print_report(results, args.json)
        return 0  # balayage : rapport seul, jamais de rouge CI
    if args.notebook:
        results = [scan_notebook(Path(args.notebook), root)]
        return _print_report(results, args.json)
    if args.base:
        results = scan_diff(args.base, root)
        return _print_report(results, args.json)
    parser.error("donner <base>, --all, --notebook ou --self-test")
    return 2


if __name__ == "__main__":
    sys.exit(main())
