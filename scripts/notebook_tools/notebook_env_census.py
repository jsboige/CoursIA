#!/usr/bin/env python
"""Census de provenance d'une serie de notebooks : quel interpreteur a produit les outputs committes ?

Le champ `metadata.language_info.version` d'un notebook enregistre l'interpreteur de sa **derniere
execution**. C'est exactement la variable que compare `check_kernel_drift.py`, et c'est le seul temoin
lisible dans le depot de *qui* a produit quoi : sur une serie re-executee par des lanes aux envs
differents, ce champ se disperse et aucun env unique ne peut plus reproduire l'ensemble des outputs.

Sert donc a **etablir ou refuter** qu'une serie a UN env canonique avant de declarer un drift
« accidentel » ou de pinner un artefact d'env (cf #17185) : si les versions sont dispersees, toute
re-execution produira du drift contre une partie du corpus, par construction.

Usage:
    python scripts/notebook_tools/notebook_env_census.py <repertoire-ou-glob> [--json]
    python scripts/notebook_tools/notebook_env_census.py <repertoire-ou-glob> --off-canon

Perimetre : un repertoire est parcouru recursivement ; les archives (`_archive*`) et les
repertoires de travail jetable (`.tmp`, `_runtime`) sont retires. Le perimetre du census
est donc **le meme** d'une mesure a l'autre.

Sortie: table version x kernelspec, total, et comptage de l'empreinte NumPy 2 (voir la reserve
ci-dessous). Sort toujours en 0 : c'est un instrument de mesure, pas un garde.

Mode `--off-canon` -- les deux predicats de convergence, et l'angle mort de l'un des deux
----------------------------------------------------------------------------
Le census compte par defaut **ce qui est ecrit**, pas ce qui est **hors canon**. Un carnet dont le
`kernelspec` est un kernel **nomme** (`coursia-ml-training`, `pyphi`, `gametheory-wsl`…) sort de
la famille « kernel generique » meme si son runtime Python est hors canon : le residuel compte
ainsi **baisse** sans qu'aucune convergence de runtime ait eu lieu. C'est un **angle mort de
mesure**, pas une convergence.

Le mode `--off-canon` rend les trois populations explicites, avec les predicats **ecrits** :

- **A -- famille kernel** : `metadata.kernelspec.name` est le kernel generique (`python3` /
  `python`) ET `metadata.language_info.version` ne commence pas par la version canon ;
- **B -- langage** : `metadata.language_info.name` commence par `python` ET la version ne commence
  pas par la version canon ;
- **angle mort** : les carnets de B qui ne sont pas dans A -- kernel nomme, ou `kernelspec`
  absent. Ils sont hors canon au meme titre que les autres : un kernel nomme est une declaration
  d'intention, pas une preuve d'execution au canon.

Un carnet **sans version declaree** n'est ni dans A ni dans B : sa version est **inconnue**, pas
« hors canon ». Il est compte a part (`version_absente`) et ne compte ni comme dette ni comme
convergence.

Reserve sur l'empreinte NumPy 2 -- instrument UNILATERAL. Le repr NumPy 2 des scalaires
(`np.float64(0.1)` au lieu de `0.1`) est cherche **dans les outputs uniquement** : la *presence*
prouve NumPy 2, l'*absence* ne prouve RIEN (un notebook qui n'imprime aucun repr de scalaire n'en
porte pas, quelle que soit sa version de NumPy). Ne jamais lire une absence comme « NumPy 1 ».
"""

from __future__ import annotations

import argparse
import collections
import glob
import json
import pathlib
import re
import sys

_NUMPY2_SCALAR = re.compile(r"np\.(?:float|int|bool|complex)\d*\(")

CANON_VERSION_PREFIX = "3.13"
GENERIC_KERNELS = frozenset({"python3", "python"})

# Repertoires retires du perimetre : les archives (_archive et ses variantes), les
# repertoires de travail jetable, et les caches. Un carnet archive n'est pas un carnet
# du corpus courant : le compter change le residuel sans changer aucune convergence.
EXCLUDED_DIRS = frozenset(
    {".git", ".tmp", "_runtime", "node_modules", "__pycache__", ".venv", "venv"}
)


def _is_excluded(path: pathlib.Path) -> bool:
    """Un chemin est exclu s'il porte un repertoire d'archive ou un repertoire exclu."""
    return any(part.startswith("_archive") or part in EXCLUDED_DIRS for part in path.parts)


def _output_text(cell: dict) -> str:
    """Texte des SORTIES d'une cellule -- jamais la source.

    Le code contient des identifiants comme `np.float64(`, qui disent ce que le notebook *appelle*,
    pas sous quel env il a tourne. Compter dans la source fabrique un faux signal (mesure: 75
    occurrences attribuees a tort a des notebooks qui n'en portent aucune en sortie).
    """
    chunks: list[str] = []
    for out in cell.get("outputs") or []:
        chunks.append("".join(out.get("text") or []))
        chunks.append("".join((out.get("data") or {}).get("text/plain") or []))
        chunks.append("".join(out.get("traceback") or []))
    return "\n".join(chunks)


def _scalar(value) -> str | None:
    """Une metadonnee d'IPython peut etre une liste ou un scalaire : on garde le scalaire.

    `metadata.language_info.version` et `metadata.kernelspec.name` sont ecrits comme un scalaire
    dans l'immense majorite des carnets, mais quelques fichiers portent une liste. Sans cette
    normalisation, le predicat compare une liste a une chaine et le residuel disparait -- un
    angle mort de mesure de plus, exactement le genre de faute que ce mode existe pour eviter.
    """
    if value is None:
        return None
    if isinstance(value, (list, tuple)):
        value = value[0] if value else None
        if value is None:
            return None
    return str(value)


def off_canon(paths: list[pathlib.Path], canon: str = CANON_VERSION_PREFIX) -> dict:
    """Les deux predicats de convergence, ecrits, et l'angle mort de l'un des deux.

    Les predicats sont litteralement ceux de la note `docs/reference/python-kernel-census.md` :

    - **A** : `kernelspec.name` est le kernel generique ET la version ne commence pas par le
      canon ;
    - **B** : `language_info.name` commence par `python` ET la version ne commence pas par le
      canon ;
    - **angle mort** : B ET NON A.

    Une version **absente** n'est pas une version hors canon : elle est **inconnue**. Le predicat
    litteral « la version ne commence pas par le canon » la compte donc (elle ne commence par
    rien), et chaque population est rapportee en deux colonnes : le total litteral, et sa part
    **a version declaree**. La difference est le nombre de carnets dont on ignore le runtime --
    ni dette, ni convergence.

    Le predicat lit `language_info.name` pour B et `kernelspec.name` pour A : ce sont deux
    champs **differents**, et les confondre (predicat B applique au `kernelspec`) reproduit
    exactement l'angle mort qu'on cherche a mesurer.
    """
    a_literal: list[str] = []
    a_declared: list[str] = []
    b_literal: list[str] = []
    b_declared: list[str] = []
    blind_spot: list[str] = []
    blind_spot_declared: list[str] = []
    version_absente: list[str] = []
    kernel_named: list[str] = []
    kernel_absent: list[str] = []

    for nb in paths:
        doc = json.loads(nb.read_text(encoding="utf-8"))
        meta = doc.get("metadata") or {}
        kernelspec = meta.get("kernelspec")
        kernelspec = kernelspec if isinstance(kernelspec, dict) else {}
        language_info = meta.get("language_info")
        language_info = language_info if isinstance(language_info, dict) else {}
        kernel = _scalar(kernelspec.get("name"))
        language = _scalar(language_info.get("name"))
        version = _scalar(language_info.get("version"))
        path = str(nb)

        if version is None:
            version_absente.append(path)

        hors_canon = version is None or not version.startswith(canon)
        if not hors_canon:
            continue

        in_a = kernel in GENERIC_KERNELS
        in_b = bool(language) and language.startswith("python")

        if in_a:
            a_literal.append(path)
            if version is not None:
                a_declared.append(path)
        if in_b:
            b_literal.append(path)
            if version is not None:
                b_declared.append(path)
        if in_b and not in_a:
            blind_spot.append(path)
            if version is not None:
                blind_spot_declared.append(path)
            if kernel is None:
                kernel_absent.append(path)
            else:
                kernel_named.append(path)

    return {
        "canon": canon,
        "a_literal": a_literal,
        "a_declared": a_declared,
        "b_literal": b_literal,
        "b_declared": b_declared,
        "blind_spot": blind_spot,
        "blind_spot_declared": blind_spot_declared,
        "blind_spot_kernel_named": kernel_named,
        "blind_spot_kernel_absent": kernel_absent,
        "version_absente": version_absente,
    }


def census(paths: list[pathlib.Path]) -> dict:
    versions: collections.Counter = collections.Counter()
    kernels: collections.Counter = collections.Counter()
    pairs: collections.Counter = collections.Counter()
    numpy2_nbs: collections.Counter = collections.Counter()
    no_version: list[str] = []
    for nb in paths:
        doc = json.loads(nb.read_text(encoding="utf-8"))
        meta = doc.get("metadata") or {}
        language_info = meta.get("language_info")
        language_info = language_info if isinstance(language_info, dict) else {}
        kernelspec = meta.get("kernelspec")
        kernelspec = kernelspec if isinstance(kernelspec, dict) else {}
        version = _scalar(language_info.get("version"))
        kernel = _scalar(kernelspec.get("name"))
        versions[str(version)] += 1
        kernels[str(kernel)] += 1
        pairs[f"{kernel} | {version}"] += 1
        if version is None:
            no_version.append(nb.name)
        hits = sum(len(_NUMPY2_SCALAR.findall(_output_text(c))) for c in doc.get("cells") or [])
        if hits:
            numpy2_nbs[str(version)] += 1
    return {
        "notebooks": len(paths),
        "versions": dict(versions.most_common()),
        "kernels": dict(kernels.most_common()),
        "pairs": dict(pairs.most_common()),
        "numpy2_marker_notebooks": dict(numpy2_nbs.most_common()),
        "no_version": no_version,
    }


def _expand(target: str) -> list[pathlib.Path]:
    """Resout `target` (repertoire, fichier, ou motif) en liste de notebooks.

    On passe par `glob.glob` (stdlib) et non `pathlib.Path().glob` : ce dernier leve
    `NotImplementedError: Non-relative patterns are unsupported` des que le motif est
    **absolu** -- precisement la forme qu'un lecteur de doc tape naturellement.

    Un repertoire est parcouru **recursivement**, et les repertoires exclus sont retires
    (voir `EXCLUDED_DIRS`) : le perimetre du census doit etre **le meme** d'une mesure a
    l'autre, sinon deux comptes qui different de quelques unites s'expliquent par le
    perimetre et non par la convergee. Un motif garde sa semantique propre (`**` traverse
    tout), mais passe lui aussi par le filtre d'exclusion.
    """
    p = pathlib.Path(target)
    if p.is_dir():
        return sorted(nb for nb in p.rglob("*.ipynb") if not _is_excluded(nb))
    if any(c in target for c in "*?["):
        found = sorted(pathlib.Path(g) for g in glob.glob(target, recursive=True))
        return [nb for nb in found if not _is_excluded(nb)]
    return [p]


def _report_off_canon(paths: list[pathlib.Path], canon: str, as_json: bool) -> int:
    """Rapporte les trois populations du mode `--off-canon`."""
    data = off_canon(paths, canon=canon)
    if as_json:
        payload = {
            "canon": data["canon"],
            "notebooks": len(paths),
            "a_literal": len(data["a_literal"]),
            "a_declared": len(data["a_declared"]),
            "b_literal": len(data["b_literal"]),
            "b_declared": len(data["b_declared"]),
            "angle_mort": len(data["blind_spot"]),
            "angle_mort_declared": len(data["blind_spot_declared"]),
            "angle_mort_kernel_named": len(data["blind_spot_kernel_named"]),
            "angle_mort_kernel_absent": len(data["blind_spot_kernel_absent"]),
            "version_absente": len(data["version_absente"]),
            "notebooks_detail": {
                "a_literal": data["a_literal"],
                "b_literal": data["b_literal"],
                "angle_mort": data["blind_spot"],
                "version_absente": data["version_absente"],
            },
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    print(f"notebooks : {len(paths)}   canon : {canon}")
    print("\n== predicat A (kernel generique) ==")
    print(f"  litteral              {len(data['a_literal']):>5}")
    print(f"  dont version declaree {len(data['a_declared']):>5}")
    print("\n== predicat B (langage python) ==")
    print(f"  litteral              {len(data['b_literal']):>5}")
    print(f"  dont version declaree {len(data['b_declared']):>5}")
    print("\n== angle mort (B et NON A) ==")
    print(f"  litteral              {len(data['blind_spot']):>5}")
    print(f"  dont version declaree {len(data['blind_spot_declared']):>5}")
    print(f"    kernel nomme        {len(data['blind_spot_kernel_named']):>5}")
    print(f"    kernel absent       {len(data['blind_spot_kernel_absent']):>5}")
    print(f"\nversion absente (inconnue) : {len(data['version_absente'])}")
    print(
        "\nReserve : une version absente n'est pas « hors canon », elle est inconnue -- elle ne"
        "\ncompte ni comme dette ni comme convergence."
    )
    return 0


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Census de provenance d'une serie de notebooks.")
    ap.add_argument("target", help="repertoire, fichier, ou glob des notebooks")
    ap.add_argument("--json", action="store_true", help="sortie JSON au lieu de la table")
    ap.add_argument(
        "--off-canon",
        action="store_true",
        help="predicats de convergence A/B et angle mort de l'un des deux",
    )
    ap.add_argument(
        "--canon",
        default=CANON_VERSION_PREFIX,
        help=f"prefixe de version canonique (defaut : {CANON_VERSION_PREFIX})",
    )
    args = ap.parse_args(argv)

    paths = _expand(args.target)
    if not paths:
        print(f"aucun notebook pour {args.target!r}", file=sys.stderr)
        return 0

    if args.off_canon:
        return _report_off_canon(paths, canon=args.canon, as_json=args.json)

    data = census(paths)
    if args.json:
        print(json.dumps(data, ensure_ascii=False, indent=2))
        return 0

    print(f"notebooks : {data['notebooks']}")
    print(f"\n== language_info.version (interpreteur des outputs committes) ==")
    for v, n in data["versions"].items():
        marker = f"  [{data['numpy2_marker_notebooks'].get(v, 0)} avec empreinte NumPy 2]" \
            if data["numpy2_marker_notebooks"].get(v) else ""
        print(f"  {v:12} {n:>5}{marker}")
    print(f"\n== kernelspec stocke ==")
    for k, n in data["kernels"].items():
        print(f"  {k:24} {n:>5}")
    print(f"\n== paires (kernelspec | version) ==")
    for p, n in data["pairs"].items():
        print(f"  {p:40} {n:>5}")
    if data["no_version"]:
        print(f"\nsans language_info.version : {len(data['no_version'])} {data['no_version'][:4]}")
    print(
        "\nReserve : l'empreinte NumPy 2 est UNILATERALE -- sa presence prouve NumPy 2, son absence"
        "\nne prouve rien (aucun controle positif). Ne pas lire une absence comme « NumPy 1 »."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
