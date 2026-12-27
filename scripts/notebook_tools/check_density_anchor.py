#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Garde d'ancrage des cellules de densite.

Une cellule markdown qui **lit un resultat** (« Lecture du resultat »,
« Interpretation », « On observe que... ») doit etre ancree sur une cellule de
code qui porte un **output reel**. Une lecture posee sur un stub d'exercice non
rempli est doublement fautive : elle commente un resultat qui n'existe pas, et
elle divulgue la reponse a l'etudiant qui n'a pas encore fait l'exercice.

Aucun organe ne verifiait ca : `validate_pr_notebooks.py` mesure
`execution_count` et les outputs d'erreur, pas le **rattachement** d'une prose a
son ancre. La regle `cell-interpretation-ordering` decrit le geste, ce script le
mesure.

Usage :

    # sur des fichiers locaux
    python scripts/notebook_tools/check_density_anchor.py notebook.ipynb ...

    # sur le diff d'une PR (compare head vs base, ne juge que les AJOUTS)
    python scripts/notebook_tools/check_density_anchor.py --pr 16492

    # cliquet local sur des carnets changes vs une ref git (voie rapide, #32037) :
    # ne juge que les cellules AJOUTEES vs la base, un constat herite n'est pas
    # impute a la PR.
    python scripts/notebook_tools/check_density_anchor.py --base origin/main carnet.ipynb

    # sortie machine
    python scripts/notebook_tools/check_density_anchor.py --pr 16492 --json

    # controles du cliquet
    python scripts/notebook_tools/check_density_anchor.py --self-test

Code de sortie : 0 si aucun defaut, 1 si au moins une lecture est mal ancree,
2 en cas d'erreur d'invocation.
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]

# Une cellule markdown est une « lecture » si elle annonce qu'elle commente un
# resultat. Volontairement large : un faux positif coute une relecture, un faux
# negatif laisse passer une divulgation.
LECTURE = re.compile(
    r"(lecture du r|interpr[ée]tation|ce que (montre|dit|nous apprend)"
    r"|r[ée]sultat\s*:|on (lit|observe|constate|voit)|attendu\s*:)",
    re.I,
)

# Marqueurs d'une cellule de code laissee a l'etudiant.
STUB = re.compile(
    r"(#\s*TODO|Exercice a completer|Exercice à compléter|#\s*Indice"
    r"|votre code ici|your code here|#\s*Etape \d)",
    re.I,
)

# En dessous de ce volume, un output est considere comme un vestige (un prompt,
# une ligne de bruit), pas comme un resultat qu'on peut commenter.
MIN_OUTPUT_BYTES = 200


def output_size(cell: dict) -> int:
    """Volume total de sortie d'une cellule, texte et donnees riches confondus."""
    total = 0
    for out in cell.get("outputs", []):
        total += len("".join(out.get("text", [])))
        total += len(json.dumps(out.get("data", {}), ensure_ascii=False))
    return total


def _run(args: list[str]) -> str:
    proc = subprocess.run(args, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")
    if proc.returncode != 0:
        raise RuntimeError((proc.stderr or "").strip()[:200])
    return proc.stdout


class BodyNotServed(Exception):
    """L'API a repondu 200 sans porter le fichier ; l'argument est le sha du blob."""


def decode_payload(payload: dict) -> list[dict]:
    """Cellules d'un notebook depuis une reponse `contents` **ou** `blobs`.

    L'API `contents` plafonne a 1 Mo : au-dela elle rend `200` avec
    `content: ""` et `encoding: "none"`. C'est un succes HTTP qui ne porte pas
    le fichier — le detecter ici evite un `JSONDecodeError` opaque a la ligne
    suivante, et rend le sha qui permet de rattraper par l'API blobs (100 Mo).
    """
    content = (payload.get("content") or "").strip()
    if not content:
        raise BodyNotServed(payload.get("sha") or "")
    raw = base64.b64decode(content).decode("utf-8", "replace")
    return json.loads(raw)["cells"]


def cells_at_ref(repo: str, path: str, ref: str) -> list[dict] | None:
    """Cellules d'un notebook a une reference donnee, gros fichiers compris."""
    try:
        payload = json.loads(_run(["gh", "api",
                                   "repos/%s/contents/%s?ref=%s" % (repo, path, ref)]))
    except RuntimeError:
        return None

    try:
        return decode_payload(payload)
    except BodyNotServed as exc:
        sha = str(exc)

    # Blob > 1 Mo : l'API git/blobs le sert jusqu'a 100 Mo.
    if not sha:
        return None
    try:
        return decode_payload(json.loads(_run(["gh", "api",
                                               "repos/%s/git/blobs/%s" % (repo, sha)])))
    except (RuntimeError, BodyNotServed, KeyError, ValueError):
        return None


def load_cells_local(ref: str, path: str) -> list[dict] | None:
    """Cellules d'un notebook a un ref git LOCAL (None = introuvable).

    Mode `--base` de la voie rapide : le garde lit la base par `git show`
    (cwd = racine du depot), sans passer par l'API `gh` ni par le numerique de
    PR. Meme patron que `check_reading_anchor.load_cells` (tranche13) : le
    verdict est un DELTA base/tete, et `git show` est disponible hors CI comme
    dedans. Un ref absent ou un fichier absent de ce ref rendent None -- pour
    un carnet NEUF (absent de la base), l'appelant interpretera ce None comme
    « base vide » et jugera toutes les cellules (tout est ajoute).
    """
    proc = subprocess.run(["git", "show", "%s:%s" % (ref, path)],
                          capture_output=True, text=True, encoding="utf-8",
                          errors="replace", cwd=REPO_ROOT)
    if proc.returncode != 0:
        return None
    try:
        return json.loads(proc.stdout)["cells"]
    except (json.JSONDecodeError, KeyError):
        return None


def repo_relative(path: str) -> str:
    """Chemin d'un notebook relatif a la racine du depot (pour `git show`).

    La voie rapide passe des chemins deja relatifs (cwd = racine) ; un appel
    local peut donner un chemin absolu sous la racine -- on le ramene a sa
    forme relative. Hors racine : rendu tel quel (le `git show` echouera alors,
    ce qui est le comportement attendu pour un fichier hors depot).
    """
    try:
        # as_posix() : `git show` attend des forward slashes, pas les backslashes
        # Windows -- un chemin a backslashes ferait echouer la lecture de la base.
        return Path(path).resolve().relative_to(REPO_ROOT).as_posix()
    except ValueError:
        return path


def audit(head_cells: list[dict], base_cells: list[dict] | None) -> list[dict]:
    """Defauts d'ancrage parmi les cellules de lecture AJOUTEES.

    `base_cells` a None fait auditer toutes les lectures du notebook (mode
    fichier local) ; sinon seules les cellules absentes de la base sont jugees,
    ce qui borne le verdict au diff.
    """
    known = set()
    if base_cells is not None:
        known = {"".join(c["source"]) for c in base_cells}

    findings = []
    for i, cell in enumerate(head_cells):
        if cell["cell_type"] != "markdown":
            continue
        source = "".join(cell["source"])
        if source in known or not LECTURE.search(source):
            continue

        # L'ancre est la cellule de code immediatement precedente.
        j = i - 1
        while j >= 0 and head_cells[j]["cell_type"] != "code":
            j -= 1
        if j < 0:
            findings.append({"cell": i, "anchor": None,
                             "reason": "lecture sans aucune cellule de code en amont"})
            continue

        anchor = head_cells[j]
        size = output_size(anchor)
        is_stub = bool(STUB.search("".join(anchor["source"])))
        if size == 0:
            findings.append({
                "cell": i, "anchor": j, "output_bytes": 0, "stub": is_stub,
                "reason": "ancre sans aucun output" + (" (stub d'exercice)" if is_stub else ""),
            })
        elif is_stub and size < MIN_OUTPUT_BYTES:
            findings.append({
                "cell": i, "anchor": j, "output_bytes": size, "stub": True,
                "reason": "ancre = stub d'exercice, output residuel de %d octets" % size,
            })
    return findings


def self_test() -> int:
    """Controles du cliquet : positifs (mord sur un ajout) et negatifs (ignore
    l'herite de la base). Un garde qui ne prouve pas qu'il tire ne doit pas
    rendre vert (#11685)."""
    ok = True

    def check(label, cond):
        nonlocal ok
        print("  [%s] %s" % ("OK " if cond else "ERR", label))
        ok = ok and cond

    def code(src, out_text=None):
        cell = {"cell_type": "code", "source": [src], "outputs": [],
                "execution_count": 1}
        if out_text is not None:
            cell["outputs"] = [{"output_type": "stream", "text": [out_text]}]
        return cell

    def md(text):
        return {"cell_type": "markdown", "source": [text]}

    # Positif : une lecture ajoutee sur un stub sans output doit etre refusee.
    head = [code("# TODO\npass"),
            md("### Lecture du resultat\nOn observe une convergence nette.")]
    f = audit(head, [])
    check("positif : lecture sur stub sans output -> 1 finding (stub)",
          len(f) == 1 and f[0]["stub"] is True)

    # Negatif fondateur du cliquet : la MEME lecture, deja dans la base, n'est
    # pas jugee -- un constat herite n'est pas impute a la PR (#32037 critere 3).
    lecture = "### Lecture du resultat\nOn observe une convergence nette."
    head = [code("# TODO\npass"), md(lecture)]
    f = audit(head, [md(lecture)])
    check("negatif : lecture heritee de la base -> 0 finding", not f)

    # Negatif : une lecture ancoree sur un vrai output n'est pas jugee.
    head = [code("print(x)", out_text="y" * 400),
            md("### Lecture du resultat\nLe score atteint 0.94.")]
    f = audit(head, [])
    check("negatif : lecture sur output reel -> 0 finding", not f)

    # Negatif : un fichier qui n'est pas un carnet au HEAD rend None (JSON
    # invalide) -- l'appelant lit ce None comme une base vide.
    non_nb = load_cells_local("HEAD", "scripts/notebook_tools/check_density_anchor.py")
    check("negatif : git show sur un fichier non-carnet -> None", non_nb is None)

    print("\nself-test:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("notebooks", nargs="*", help="fichiers .ipynb locaux")
    parser.add_argument("--pr", type=int, help="numero de PR : n'audite que les cellules ajoutees")
    parser.add_argument("--base", help="ref git LOCAL de la base (ex. origin/main) : "
                                       "ne juge que les cellules AJOUTEES vs cette base "
                                       "(cliquet -- #32037 critere 3)")
    parser.add_argument("--repo", default="jsboige/CoursIA")
    parser.add_argument("--json", action="store_true", dest="as_json")
    parser.add_argument("--self-test", action="store_true",
                        help="controles positifs/negatifs du cliquet (lecon #11685)")
    args = parser.parse_args(argv)

    if args.self_test:
        return self_test()

    if not args.notebooks and args.pr is None:
        parser.error("donner des notebooks ou --pr")

    results = []

    if args.pr is not None:
        meta = json.loads(_run(["gh", "pr", "view", str(args.pr), "-R", args.repo,
                                "--json", "headRefOid,baseRefOid,files"]))
        paths = [f["path"] for f in meta["files"] if f["path"].endswith(".ipynb")]
        for path in paths:
            head = cells_at_ref(args.repo, path, meta["headRefOid"])
            if head is None:
                results.append({"path": path, "error": "notebook illisible au head (blob non servi par contents ni blobs)"})
                continue
            base = cells_at_ref(args.repo, path, meta["baseRefOid"]) or []
            results.append({"path": path, "findings": audit(head, base)})

    for path in args.notebooks:
        with open(path, encoding="utf-8") as handle:
            head_cells = json.load(handle)["cells"]
        if args.base is not None:
            # Cliquet (#32037 critere 3) : on ne juge que les cellules absentes de
            # la base. Un carnet NEUF (absent de la base) rend une base vide ->
            # toutes ses cellules sont des ajouts, toutes sont jugees.
            base_cells = load_cells_local(args.base, repo_relative(path))
            results.append({"path": path,
                            "findings": audit(head_cells, base_cells or [])})
        else:
            results.append({"path": path,
                            "findings": audit(head_cells, None)})

    failed = any(r.get("findings") for r in results)

    if args.as_json:
        print(json.dumps({"ok": not failed, "results": results},
                         ensure_ascii=False, indent=2))
    else:
        for result in results:
            name = os.path.basename(result["path"])
            if "error" in result:
                print("??  %s : %s" % (name, result["error"]))
            elif not result["findings"]:
                print("OK  %s" % name)
            else:
                print("!!  %s" % name)
                for f in result["findings"]:
                    anchor = "c%s" % f["anchor"] if f["anchor"] is not None else "-"
                    print("      cellule %-4s ancre %-5s %s" % (f["cell"], anchor, f["reason"]))
        if failed:
            print("\nUne cellule de lecture doit suivre une cellule de code qui a REELLEMENT produit\n"
                  "le resultat commente. Sur un stub d'exercice, elle divulgue la reponse.")

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
