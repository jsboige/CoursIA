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
    python scripts/notebook_tools/notebook_env_census.py <repertoire-ou-glob> --eligibility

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


# --- La partition d'eligibilite ------------------------------------------------
#
# « Hors canon » n'est pas « convergable » : la population hors canon se partage en
# familles de **dette reelle** et de **non-dette**. Les decisions D1-D5 de la note
# (`docs/reference/python-kernel-census.md` § 8) les tracent deja -- a la main. L'organe
# les calcule, pour que la note cesse d'etre un tableau recopie.
#
#   outillage           le carnet n'est pas un carnet de cours : il vit hors de
#                       `MyIA.AI.Notebooks/` et atteste un runtime qui lui est propre
#                       (D2).
#   plateforme          la famille QC Cloud : l'interpreteur est fixe par la
#                       plateforme, qui execute les algorithmes deployes sur son propre
#                       canon (D1).
#   contrat             la serie epingle un environnement que le canon ne peut pas
#                       heberger : converger y produirait une regression (D5).
#   hors_canon_avance   la version declaree est plus recente que le canon : converger
#                       serait une retrogradation, pas une convergence (D3).
#   inconnu             aucune version declaree : le runtime est ignore, pas hors canon.
#   actionnable         le reste -- la seule famille que la re-execution traite :
#     dont canonique      le saut vers le canon est dans la table des transitions
#                         canoniques de `check_kernel_drift.py` : le fixer suffit.
#     dont hors_table     le saut n'y est pas : converger demande une decision de
#                         politique (entree de table portee, ou modernisation), pas un
#                         fixer.
#
# La lecture des pins d'environnement n'est pas reimplementee : le detecteur natif
# (`check_kernel_drift.canonical_env_hint`) fait deja le travail, avec les memes regex
# et la meme marche d'ancetres. Le census l'appelle et lui pose la question -- « ce pin
# peut-il heberger le CANON ? » -- en passant la version canonique en
# `base_language_version` : son `version_conflict` repond.

COURSE_ROOT = "MyIA.AI.Notebooks/"
PLATFORM_ROOT = "MyIA.AI.Notebooks/QuantConnect/"

# La majeure de NumPy que porte le canon local (`coursia-canonical` : numpy 2.5.2).
# Un pin `numpy<2` interdit cette ligne : le carnet ne peut pas tourner dans le canon.
CANON_NUMPY_MAJOR = 2


def _load_kernel_drift():
    """Charge l'organe natif de lecture des pins d'environnement.

    L'import est local au module, jamais global : le census est un instrument
    autonome, il ne doit pas dependre d'un `sys.path` prepare par l'appelant.
    """
    here = pathlib.Path(__file__).resolve().parent
    if str(here) not in sys.path:
        sys.path.insert(0, str(here))
    import check_kernel_drift

    return check_kernel_drift


def _rel_to_root(path: pathlib.Path, root: pathlib.Path) -> str:
    """Chemin du carnet relatif a la racine du depot (posix), pour comparer a un prefixe."""
    try:
        return path.resolve().relative_to(root.resolve()).as_posix()
    except ValueError:
        return path.as_posix()


def _numpy_pin_excludes(pin: str | None, major: int = CANON_NUMPY_MAJOR) -> bool:
    """Le pin interdit-il la majeure `major` de NumPy ?

    Lecture par borne superieure : une borne `< 2` (ou `< 2.0`) exclut la ligne 2.x.
    Le cas `< 2.0.1` -- qui exclut 2.0.0 mais admet 2.0.1 -- est traite comme
    **excluant** : un contrat est une decision de dette (« ce carnet peut-il converger
    ? »), pas une deduction de compatibilite fine. En cas de doute, on ne converge pas :
    converger un carnet sous une pile incompatible produit une regression, la seule
    issue que la note refuse par principe.
    """
    if not pin:
        return False
    for match in re.finditer(r"<\s*(\d+)(?:\.(\d+))?", str(pin)):
        bound = int(match.group(1))
        minor = match.group(2)
        if bound < major or (bound == major and minor in (None, "0")):
            return True
    return False


def _companion_requirements(path: pathlib.Path) -> pathlib.Path | None:
    """Le fichier de dependances **par carnet** (`<carnet>-requirements.txt`).

    Le depot a deux conventions : `requirements.txt` / `pyproject.toml` -- lues par le
    detecteur natif -- et `<carnet>-requirements.txt`, un fichier par carnet, qui
    s'adresse a ce carnet seul. Le detecteur natif ne voit pas la seconde : sa marche
    d'ancetres s'arrete aux deux premiers noms.

    L'angle n'est pas cosmetique : `KNOTS-05-…-Python-requirements.txt` epingle
    `numpy>=1.24,<2.0`, et sans cette lecture la partition classerait ce carnet
    « actionnable » alors que son pin interdit le canon.
    """
    companion = path.with_name(path.stem + "-requirements.txt")
    return companion if companion.is_file() else None


def _pin_conflict(ckd, path: pathlib.Path, root: pathlib.Path, canon: str, numpy_major: int):
    """Renvoie `(motif, detail)` si un artefact d'environnement interdit le canon.

    Deux sources, dans cet ordre : l'artefact d'ancetre (detecteur natif), puis le
    fichier de dependances par carnet (convention propre au depot).
    """
    hint = ckd.canonical_env_hint(str(path), root=str(root), base_language_version=canon)
    if hint:
        if hint.get("version_conflict"):
            return "requires-python", hint.get("requires_python")
        if _numpy_pin_excludes(hint.get("numpy_pin"), numpy_major):
            return "numpy", hint.get("numpy_pin")

    companion = _companion_requirements(path)
    if companion is not None:
        text = companion.read_text(encoding="utf-8", errors="replace")
        spec = ckd._REQUIRES_PYTHON_RE.search(text)
        if spec and ckd._requires_python_allows(spec.group(1), canon) is False:
            return "requires-python", spec.group(1)
        pin = ckd._NUMPY_PIN_RE.search(text)
        if pin and _numpy_pin_excludes(pin.group(1), numpy_major):
            return "numpy", pin.group(1)
    return None, None


def eligibility(
    paths: list[pathlib.Path],
    canon: str = CANON_VERSION_PREFIX,
    root: pathlib.Path | None = None,
    numpy_major: int = CANON_NUMPY_MAJOR,
) -> dict:
    """Partitionne la population hors canon par eligibilite a converger.

    La population consideree est celle des predicats A et B reunis : un carnet dont le
    `language_info` n'est pas du Python et dont le `kernelspec` n'est pas generique
    n'est pas un carnet Python, whatever sa version.

    Le saut vers le canon est evalue avec la **table des transitions canoniques** de
    l'organe natif : c'est elle qui dit, au repos, quels sauts sont admissibles. Un
    carnet dont la version declaree est une 3.8 ou une 3.9 n'en fait pas partie -- le
    passage au canon y est une decision, pas un fixer.
    """
    ckd = _load_kernel_drift()
    root = pathlib.Path(root) if root else pathlib.Path.cwd()
    canon_version = ckd._version_tuple(canon)

    familles: dict[str, list[str]] = {
        "outillage": [],
        "plateforme": [],
        "contrat": [],
        "hors_canon_avance": [],
        "inconnu": [],
        "actionnable_canonique": [],
        "actionnable_hors_table": [],
    }
    motifs: list[tuple[str, str]] = []
    familles_detail: dict[str, dict[str, str]] = {}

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

        candidat_python = bool(language) and language.startswith("python") or kernel in GENERIC_KERNELS
        if not candidat_python:
            continue
        if version is not None and version.startswith(canon):
            continue

        rel = _rel_to_root(nb, root)
        if not rel.startswith(COURSE_ROOT):
            famille = "outillage"
        elif rel.startswith(PLATFORM_ROOT):
            famille = "plateforme"
        else:
            motif, detail = _pin_conflict(ckd, nb, root, canon, numpy_major)
            if motif:
                famille = "contrat"
                motifs.append((rel, f"{motif}={detail}"))
            elif version is None:
                famille = "inconnu"
            else:
                base_version = ckd._version_tuple(version)
                if base_version and canon_version and base_version > canon_version:
                    famille = "hors_canon_avance"
                else:
                    base_info = {
                        "kernelspec_name": kernel or "",
                        "language_version": version or "",
                    }
                    head_info = {
                        "kernelspec_name": kernel or "",
                        "language_version": canon,
                    }
                    transition = ckd.accepted_canonical_transition(
                        base_info, head_info, nb_path=str(nb)
                    )
                    famille = "actionnable_canonique" if transition else "actionnable_hors_table"

        familles[famille].append(rel)
        familles_detail[rel] = {"famille": famille, "version": version or ""}

    return {
        "canon": canon,
        "numpy_major": numpy_major,
        "familles": familles,
        "details": familles_detail,
        "contrats": motifs,
        "hors_canon": sum(len(v) for v in familles.values()),
    }


def _report_eligibility(
    paths: list[pathlib.Path], canon: str, as_json: bool, root: pathlib.Path | None
) -> int:
    """Rapporte la partition d'eligibilite."""
    data = eligibility(paths, canon=canon, root=root)
    familles = data["familles"]
    if as_json:
        payload = {
            "canon": data["canon"],
            "numpy_major": data["numpy_major"],
            "notebooks": len(paths),
            "hors_canon": data["hors_canon"],
            "familles": {k: len(v) for k, v in familles.items()},
            "notebooks_detail": familles,
            "contrats": data["contrats"],
        }
        print(json.dumps(payload, ensure_ascii=False, indent=2))
        return 0

    print(f"notebooks : {len(paths)}   canon : {data['canon']}")
    print(f"\n== partition d'eligibilite (hors canon : {data['hors_canon']}) ==")
    for name in (
        "outillage",
        "plateforme",
        "contrat",
        "hors_canon_avance",
        "inconnu",
        "actionnable_canonique",
        "actionnable_hors_table",
    ):
        print(f"  {name:26} {len(familles[name]):>5}")
    if data["contrats"]:
        print("\n== motifs de contrat ==")
        for rel, motif in data["contrats"]:
            print(f"  {motif:28} {rel}")
    print(
        "\nReserve : « actionnable » dit ce que le contrat et le nom de noyau autorisent."
        "\nIl ne dit pas que le carnet s'execute : la lecture du code (GPU, service externe,"
        "\nmodele absent) reste un verdict a confirmer par une execution."
    )
    return 0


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
    ap.add_argument(
        "--eligibility",
        action="store_true",
        help="partitionne les carnets hors canon par eligibilite a converger",
    )
    ap.add_argument(
        "--root",
        default=None,
        help="racine du depot pour la lecture des artefacts d'environnement (defaut : repertoire courant)",
    )
    args = ap.parse_args(argv)

    paths = _expand(args.target)
    if not paths:
        print(f"aucun notebook pour {args.target!r}", file=sys.stderr)
        return 0

    if args.eligibility:
        root = pathlib.Path(args.root) if args.root else pathlib.Path.cwd()
        return _report_eligibility(paths, canon=args.canon, as_json=args.json, root=root)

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
