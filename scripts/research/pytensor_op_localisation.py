#!/usr/bin/env python3
"""Localisation de l'operation compilee responsable de l'ecart de logp (#31209).

Ce que l'issue laisse ouvert
----------------------------
L'observation de #31209 est etablie : a modele, graine et code identiques, la
log-probabilite d'un modele hierarchique non centre differe selon que les
fonctions compilees viennent de la memoire ou du cache disque de PyTensor. Les
pistes numeriques ont ete mesurees (ecart de logp de quelques ULP, gradients
identiques bit a bit, controles `numba__cache=False` et `numba__fastmath=False`
sans divergence). Ce qui n'est **pas** etabli, et que la commentation du 26/12
resume ainsi : « l'operation compilee qui produit l'ecart n'est pas identifiee ».

Ce module repond a cette question par la mesure, pas par le raisonnement.

La methode
----------
Le graphe `logp` du modele est **sonde noeud par noeud** : on recompile le
graphe de l'issue en conservant tous ses noeuds comme sorties, et on releve la
valeur de chaque noud, en hexadecimal, donc bit a bit. Les deux etats compares
sont :

  * l'etat **froid** : premier processus sur un dossier de compilation neuf ;
  * l'etat **chaud** : second processus sur le **meme** dossier -- le cache
    numba y a ete ecrit par le premier processus, il est donc relu.

Un noeud dont la valeur differe entre les deux etats designe l'operation
compilee responsable ; les noeuds dont la valeur est identique ecartent le
reste du graphe. L'appariement des noeuds est **structurel** (operation et
operations d'entree), jamais positional : l'ordre des noeuds du graphe reecrit
depend de la graine de hachage du processus -- mesure -- et l'ordre des deux
etats n'est pas toujours le meme. Les processus de sondage sont donc lances
avec `PYTHONHASHSEED=0`, pour que la seule variable qui change entre les deux
etats reste l'etat du cache. Trois controles sont mesures dans la meme boucle,
avec le meme protocole :

  * `no_fusion` : la reecriture de fusion est desactivee ;
  * `no_numba_cache` : le cache numba est desactive ;
  * `no_fastmath` : le mode fastmath de numba est desactive.

Un controle qui fait disparaitre l'ecart etablit une condition ** necessaire**
de l'ecart. LAgregat ecrit par `--json` est falsifiable : il contient les
valeurs hexagonales mesurees, l'inventaire des fichiers de cache ecrits et
re lus, et le verdict. Il ne contient **aucun chemin de machine** : les
chemins de la machine productrice sont remplaces par des jetons (`{OUT_DIR}`,
`{REPO}`, `{HOME}`) et l'ecriture est refusee s'il en reste un.

Usage :
    python scripts/research/pytensor_op_localisation.py run \\
        --out-dir <dossier> --json <fichier.json> [--n-points N]

    python scripts/research/pytensor_op_localisation.py probe \\
        --compiledir <dossier> --out <fichier.json> [--variant <nom>]

Le modele, la graine de donnees et les points de sondage sont ceux de
`scripts/research/pytensor_cache_repro.py` : ils ne sont pas modifies, ils
sont importes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[2]
RESEARCH_DIR = REPO_ROOT / "scripts" / "research"

# Variantes mesurees. Chacune porte les options passees a PyTensor dans
# l'environnement du processus fils : `base_compiledir` y est ajoute par le
# parent, il n'est donc pas ici.
VARIANTS: dict[str, dict[str, str]] = {
    "default": {},
    "no_fusion": {"optimizer_excluding": "fusion"},
    "no_numba_cache": {"numba__cache": "False"},
    "no_fastmath": {"numba__fastmath": "False"},
}

# Le controle qui doit etre cite en premier dans le rapport : c'est celui qui
# etablit que l'ecart porte sur un noeud **fusionne**.
CONTROL_ORDER = ("no_fusion", "no_numba_cache", "no_fastmath")


def _utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def pytensor_flags(compiledir: Path, variant: str) -> str:
    """Construit la ligne `PYTENSOR_FLAGS` du processus fils.

    `base_compiledir` est toujours pose : c'est lui qui rend l'etat froid et
    l'etat chaud comparables, le cache numba y etant ecrit (mesure :
    `NUMBA_DEBUG_CACHE=1` montre `data saved` au passage froid et
    `data loaded` au passage chaud).

    Le chemin est ecrit en **barres obliques**. Avec des antislashs Windows,
    PyTensor mange les separateurs : le cache atterrit alors dans un
    repertoire malforme (`D:CoursIA-2.tmp<nom>`) et le dossier de compilation
    que l'on croit controller reste vide. C'est un piege mesure : le cache
    part ailleurs, l'inventaire du dossier annonce zero fichier, et l'on
    croit a une compilation sans cache alors que le cache existe -- ailleurs.
    """
    parts = [f"base_compiledir={compiledir.as_posix()}"]
    for key, value in VARIANTS[variant].items():
        parts.append(f"{key}={value}")
    return ",".join(parts)


def cache_inventory(compiledir: Path) -> dict[str, Any]:
    """Inventorie le cache ecrit dans le dossier de compilation.

    C'est la trace materielle de l'etat : un etat froid n'a que des fichiers
    ecrits par lui-meme, un etat chaud relit ceux-la. L'inventaire est
    relatif au dossier, jamais absolu : l'agregat est commite.
    """
    entries: list[dict[str, Any]] = []
    for path in sorted(compiledir.rglob("*")):
        if path.is_file():
            entries.append(
                {
                    "path": path.relative_to(compiledir).as_posix(),
                    "size": path.stat().st_size,
                }
            )
    digest = hashlib.sha256(
        "\n".join(f"{e['path']}:{e['size']}" for e in entries).encode()
    ).hexdigest()[:16]
    return {"n_files": len(entries), "digest": digest, "files": entries}


def _ancre_chemin(path: Path) -> bool:
    """Vrai si le chemin porte une racine de lecteur, de partage ou de systeme.

    `Path.is_absolute()` est faux sous POSIX pour `D:/machine/essai` : ce
    chemin y est *relatif*. Il porte pourtant la racine d'une machine
    Windows, et c'est la graphie que l'agregat peut contenir.
    """
    texte = str(path)
    return (
        path.is_absolute()
        or bool(re.match(r"^[A-Za-z]:[\\/]", texte))
        or texte.startswith("\\\\")
    )


def _aiguilles(path: Path) -> list[str]:
    """Les graphies d'un chemin a effacer de l'agregat, la plus longue d'abord.

    Deux graphies comptent : la forme **resolue** (le chemin tel que le
    systeme de fichiers le designe) et la forme **brute** (celle que
    l'appelant a ecrite, et que l'agregat porte). Sous Linux, la forme
    resolue d'un `out_dir` relatif est prefixee par le repertoire courant :
    elle ne matche jamais la forme brute que porte le JSON. Sans la forme
    brute, le scrub est mort sur tout runner non-Windows -- c'est-a-dire
    sur le runner qui produit l'agregat.

    Une aiguille sans separateur (`essai`) remplacerait le mot partout dans
    le JSON : elle est ecartee.
    """
    formes: list[str] = []
    for candidat in (path.resolve(), path):
        if not _ancre_chemin(candidat):
            continue
        for forme in (candidat.as_posix(), str(candidat)):
            if (
                forme
                and len(forme) > 1
                and forme not in (".", "..")
                and ("/" in forme or "\\" in forme)
                and forme not in formes
            ):
                formes.append(forme)
    return sorted(formes, key=len, reverse=True)


def scrub_machine_paths(text: str, out_dir: Path) -> str:
    """Remplace les chemins de machine par des jetons stables.

    L'agregat est commite : il ne doit porter ni le dossier de travail de la
    machine, ni sa racine de depot, ni le dossier personnel de l'utilisateur.
    Precedent : la suite de revue du 25/12 (#34596) avait refuse un agregat
    qui portait 16 chemins de machine.

    L'ordre des racines est significant : le dossier de travail d'abord,
    puis la racine de depot, puis le dossier personnel. Sous CI, le dossier
    personnel est un **prefixe** de la racine de depot : l'inverse
    laisserait `{HOME}/work/...` dans l'agregat.
    """
    for path, token in (
        (out_dir, "{OUT_DIR}"),
        (REPO_ROOT, "{REPO}"),
        (Path.home(), "{HOME}"),
    ):
        for needle in _aiguilles(path):
            text = text.replace(needle, token)
    return text


def assert_no_machine_path(text: str) -> None:
    """Refuse d'ecrire un agregat qui porterait un chemin absolu de machine.

    Controle fail-closed : une racine de lecteur (`C:/`, `D:/`) ou un
    dossier personnel dans le JSON commite le rend irreproductible sur une
    autre machine etait signale comme un defaut de l'agregat.
    """
    leftovers = re.findall(r"[A-Za-z]:[\\/][^\"\s]*", text)
    leftovers += re.findall(r"\\\\Users\\\\[^\"\s]*", text)
    if leftovers:
        raise SystemExit(
            "chemins de machine residuels dans l'agregat : "
            f"{sorted(set(leftovers))[:3]}"
        )


def hex_ulp(left: str, right: str) -> float:
    """Distance en ULP entre deux flottants hexadecimaux.

    Les deux valeurs sont issues de la meme famille (meme signe) : la distance
    est la difference des motifs binaires lus comme entiers, ce qui donne
    l'ecart minimal representable entre les deux.
    """
    if left == right:
        return 0.0
    try:
        a = float.fromhex(left)
        b = float.fromhex(right)
    except ValueError:
        return float("nan")
    ia = int.from_bytes(_bits(a), "big", signed=True)
    ib = int.from_bytes(_bits(b), "big", signed=True)
    return float(abs(ia - ib))


def _bits(value: float) -> bytes:
    import struct

    return struct.pack(">d", value)


# --------------------------------------------------------------------------
# Processus fils : la sonde
# --------------------------------------------------------------------------


def probe(compiledir: Path, out_path: Path, variant: str, n_points: int) -> int:
    """Sonde le graphe `logp` noeud par noeud et ecrit le JSON de mesure.

    Le processus doit poser `PYTENSOR_FLAGS` **avant** d'importer pytensor :
    le dossier de compilation est lu au moment de l'import, pas apres.
    """
    os.environ["PYTENSOR_FLAGS"] = pytensor_flags(compiledir, variant)
    sys.path.insert(0, str(RESEARCH_DIR))

    import numpy as np
    import pytensor

    import pytensor_cache_repro as organ

    model, _ = organ.build_model()
    points = organ.probe_points()[:n_points]
    base = model.initial_point()
    shapes = [(v.name, np.asarray(base[v.name]).shape) for v in model.value_vars]

    def to_point(x: list[float]) -> dict[str, Any]:
        point: dict[str, Any] = {}
        cursor = 0
        for name, shape in shapes:
            size = int(np.prod(shape)) if shape else 1
            chunk = np.asarray(x[cursor : cursor + size])
            cursor += size
            point[name] = chunk.reshape(shape)
        return point

    logp_fn = model.compile_logp()
    pfunc = logp_fn.f
    fgraph = pfunc.maker.fgraph
    inputs = list(fgraph.inputs)
    nodes = [node for node in fgraph.apply_nodes if len(node.outputs) == 1]
    outs = [node.outputs[0] for node in nodes]

    fn = None
    errors: list[str] = []
    for kwargs in (
        {"on_unused_input": "ignore"},
        {"on_unused_input": "ignore", "accept_inplace": True},
    ):
        try:
            fn = pytensor.function(inputs, outs, **kwargs)
            break
        except TypeError as exc:
            errors.append(str(exc))
    if fn is None:
        raise SystemExit("sondage impossible : " + " | ".join(errors))

    values: list[list[str]] = [[] for _ in outs]
    for x in points:
        point = to_point(x)
        args = [point[inp.name] for inp in inputs]
        results = fn(*args)
        for i, value in enumerate(results):
            array = np.asarray(value)
            values[i].append(float(array.ravel()[0]).hex() if array.size else "")

    index_of = {id(node): i for i, node in enumerate(nodes)}
    payload = {
        "variant": variant,
        "compiledir": compiledir.as_posix(),
        "pytensor_flags": os.environ["PYTENSOR_FLAGS"],
        "pytensor_version": pytensor.__version__,
        "n_points": len(points),
        "nodes": [
            {
                "index": i,
                "op": str(node.op),
                "inputs": [
                    str(inp.owner.op) if inp.owner else "input" for inp in node.inputs
                ],
                "input_indices": [
                    index_of.get(id(inp.owner), -1) if inp.owner else -1
                    for inp in node.inputs
                ],
                "values": values[i],
            }
            for i, node in enumerate(nodes)
        ],
        "logp": [float(logp_fn(to_point(x))).hex() for x in points],
        "cache": cache_inventory(compiledir),
    }
    out_path.write_text(json.dumps(payload, indent=1), encoding="utf-8")
    return 0


# --------------------------------------------------------------------------
# Comparaison
# --------------------------------------------------------------------------


def node_signature(node: dict[str, Any]) -> str:
    """Signature structurelle d'un noeud : son operation et celles de ses entrees.

    L'ordre des noeuds dans le graphe reecrit **depend de la graine de
    hachage du processus** (mesure : deux processus de meme code donnent deux
    ordres differents, `PYTHONHASHSEED=0` les rend identiques). Comparer les
    noeuds par indice revient donc a apparier des noeuds differents et
    produirait un verdict faux. L'appariement se fait sur la signature.
    """
    return node["op"] + " <= (" + " ; ".join(node.get("inputs", [])) + ")"


def compare_states(cold: dict[str, Any], warm: dict[str, Any]) -> dict[str, Any]:
    """Compare deux etats noeud par noeud et nommer l'operation fautive.

    Un noeud dont les valeurs different est un noeud dont le **code compile**
    differe : le graphe, lui, est identique (les signatures structurelles des
    noeuds sont comparees et doivent l'etre).

    L'appariement est **structurel**, pas positional : les noeuds sont groupes
    par signature, puis apparies dans chaque groupe. L'ordre des noeuds dans
    le graphe reecrit varie d'un processus a l'autre (graine de hachage), et un
    appariement par indice comparerait des noeuds sans rapport.
    """
    cold_groups: dict[str, list[dict[str, Any]]] = {}
    warm_groups: dict[str, list[dict[str, Any]]] = {}
    for node in cold["nodes"]:
        cold_groups.setdefault(node_signature(node), []).append(node)
    for node in warm["nodes"]:
        warm_groups.setdefault(node_signature(node), []).append(node)

    graph_same = {
        signature: len(nodes) for signature, nodes in cold_groups.items()
    } == {signature: len(nodes) for signature, nodes in warm_groups.items()}
    order_same = [node["op"] for node in cold["nodes"]] == [
        node["op"] for node in warm["nodes"]
    ]

    differing: list[dict[str, Any]] = []
    for signature, cold_nodes in cold_groups.items():
        warm_nodes = warm_groups.get(signature, [])
        for node_cold, node_warm in zip(cold_nodes, warm_nodes):
            if node_cold["values"] != node_warm["values"]:
                ulps = [
                    hex_ulp(a, b)
                    for a, b in zip(node_cold["values"], node_warm["values"])
                ]
                differing.append(
                    {
                        "index": node_cold["index"],
                        "op": node_cold["op"],
                        "inputs": node_cold["inputs"],
                        "n_points_differing": sum(
                            1
                            for a, b in zip(node_cold["values"], node_warm["values"])
                            if a != b
                        ),
                        "max_ulp": max(ulps) if ulps else 0.0,
                        # Les valeurs mesurees, en hexadecimal : l'agregat
                        # porte ainsi la preuve au bit, sans dependre des
                        # fichiers de sonde.
                        "values_cold": list(node_cold["values"]),
                        "values_warm": list(node_warm["values"]),
                    }
                )

    # Un noeud dont la valeur differe et dont **aucune** entree ne differe
    # est la SOURCE de l'ecart : c'est lui qui le produit. Les autres noeuds
    # differents le heritent (ils consomment la source). Le critere porte sur
    # les operations d'entree : une entree qui differe se reconnait a son
    # operation, pas a son indice (l'ordre des noeuds varie d'un processus a
    # l'autre).
    differing_ops = {node["op"] for node in differing}
    sources = [
        node
        for node in differing
        if not (set(node.get("inputs", [])) & differing_ops)
    ]
    consumers = [node for node in differing if node not in sources]

    logp_ulps = [hex_ulp(a, b) for a, b in zip(cold["logp"], warm["logp"])]
    return {
        "graph_signatures_identical": graph_same,
        "node_order_identical": order_same,
        "n_nodes": len(cold["nodes"]),
        "n_nodes_differing": len(differing),
        "differing_nodes": differing,
        "source_nodes": sources,
        "consumer_nodes": consumers,
        "n_logp_differing": sum(1 for a, b in zip(cold["logp"], warm["logp"]) if a != b),
        "max_ulp_logp": max(logp_ulps) if logp_ulps else 0.0,
        "logp_cold": cold["logp"],
        "logp_warm": warm["logp"],
    }


def _run_child(compiledir: Path, out_path: Path, variant: str, n_points: int) -> None:
    """Lance le processus fils de sondage et verifie qu'il a reussi."""
    command = [
        sys.executable,
        str(Path(__file__).resolve()),
        "probe",
        "--compiledir",
        str(compiledir),
        "--out",
        str(out_path),
        "--variant",
        variant,
        "--n-points",
        str(n_points),
    ]
    # `PYTHONHASHSEED=0` : l'ordre des noeuds dans le graphe reecrit depend de
    # la graine de hachage du processus (mesure : deux processus de meme code
    # donnent deux ordres differents, et l'appariement par indice compareait
    # alors des noeuds sans rapport). Fixer la graine rend le graphe
    # reecrit **comparable** entre les deux etats : la seule variable qui
    # change reste l'etat du cache.
    env = dict(os.environ)
    env["PYTHONHASHSEED"] = "0"
    result = subprocess.run(
        command,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=str(REPO_ROOT),
        env=env,
    )
    if result.returncode != 0:
        raise SystemExit(
            f"le sondage '{variant}' a echoue (code {result.returncode}) :\n"
            f"{result.stdout[-2000:]}\n{result.stderr[-2000:]}"
        )


def run(out_dir: Path, json_path: Path, n_points: int) -> int:
    """Mesure les quatre variantes et ecrit l'agregat falsifiable."""
    out_dir.mkdir(parents=True, exist_ok=True)
    variants: dict[str, Any] = {}

    for name in VARIANTS:
        compiledir = out_dir / name
        compiledir.mkdir(parents=True, exist_ok=True)
        cold_path = out_dir / f"{name}-cold.json"
        warm_path = out_dir / f"{name}-warm.json"
        # Etat froid : premier processus sur le dossier neuf. Etat chaud :
        # second processus sur le meme dossier -- le cache ecrit par le premier
        # y est relu.
        _run_child(compiledir, cold_path, name, n_points)
        _run_child(compiledir, warm_path, name, n_points)
        cold = json.loads(cold_path.read_text(encoding="utf-8"))
        warm = json.loads(warm_path.read_text(encoding="utf-8"))
        comparison = compare_states(cold, warm)
        variants[name] = {
            "comparison": comparison,
            "cache_cold": cold["cache"],
            "cache_warm": warm["cache"],
            "pytensor_flags": cold["pytensor_flags"],
            "pytensor_version": cold["pytensor_version"],
            "probe_cold": cold_path.as_posix(),
            "probe_warm": warm_path.as_posix(),
        }

    reference = variants["default"]["comparison"]
    reference_sources = {
        node["op"] for node in reference.get("source_nodes", reference["differing_nodes"])
    }

    controls = {}
    for name in CONTROL_ORDER:
        comparison = variants[name]["comparison"]
        controls[name] = {
            "n_nodes_differing": comparison["n_nodes_differing"],
            "n_logp_differing": comparison["n_logp_differing"],
            "divergence_present": comparison["n_nodes_differing"] > 0,
        }

    # Un controle est une condition NECESSAIRE de l'ecart quand il le fait
    # disparaitre : sans lui, les deux etats coincident.
    necessary = [
        name for name in CONTROL_ORDER if not controls[name]["divergence_present"]
    ]
    # Les conditions necessaires designent le noeud porte par l'ecart : ce sont
    # les noeuds qui different dans l'etat de reference et qui cessent de
    # differer dans un etat ou la condition est levee.
    localized: list[str] = []
    for name in necessary:
        ops = {node["op"] for node in variants[name]["comparison"]["differing_nodes"]}
        localized.extend(sorted(reference_sources - ops))
    localized = sorted(set(localized))

    cache_cold = variants["default"]["cache_cold"]
    cache_warm = variants["default"]["cache_warm"]
    verdict = {
        "divergence_present_in_reference": reference["n_nodes_differing"] > 0,
        "graph_signatures_identical": reference["graph_signatures_identical"],
        "node_order_identical": reference["node_order_identical"],
        "operation_responsable": localized,
        "noeuds_qui_heritent_de_l_ecart": [
            node["op"] for node in reference.get("consumer_nodes", [])
        ],
        "conditions_necessaires": necessary,
        "max_ulp_logp_reference": reference["max_ulp_logp"],
        "cache_round_trip": {
            "fichiers_pendant_l_etat_froid": cache_cold["n_files"],
            "fichiers_pendant_l_etat_chaud": cache_warm["n_files"],
            "digest_froid": cache_cold["digest"],
            "digest_chaud": cache_warm["digest"],
            "cache_present_dans_les_deux_etats": (
                cache_cold["n_files"] > 0 and cache_warm["n_files"] > 0
            ),
            "cache_inchange_par_l_etat_chaud": cache_cold["digest"] == cache_warm["digest"],
        },
    }

    aggregate = {
        "schema": 1,
        "issue": 31209,
        "generated_by": "scripts/research/pytensor_op_localisation.py",
        "generated_at_utc": _utc_now(),
        "title": "Localisation de l'operation compilee responsable de l'ecart de logp",
        "question": (
            "Quelle operation compilee produit l'ecart de log-probabilite entre "
            "l'etat froid et l'etat chaud du cache PyTensor ?"
        ),
        "protocol": {
            "model": "scripts/research/pytensor_cache_repro.py::build_model (inchange)",
            "probe_points": n_points,
            "states": [
                "froid : premier processus sur un dossier de compilation neuf",
                "chaud : second processus sur le meme dossier (cache relu)",
            ],
            "measurement": "valeurs hexadecimales noeud par noeud du graphe logp",
            "variants": {name: VARIANTS[name] for name in VARIANTS},
        },
        "verdict": verdict,
        "reference_comparison": reference,
        "controls": controls,
        "variants": variants,
        "note": (
            "Les valeurs hexadecimales noeud par noeud sont dans `variants[*].comparison` ; "
            "les series completes des points de sondage restent dans les fichiers de sonde "
            "cites (`probe_cold`, `probe_warm`), hors du depot quand le dossier de travail "
            "n'est pas versionne."
        ),
    }
    json_path.parent.mkdir(parents=True, exist_ok=True)
    payload = scrub_machine_paths(json.dumps(aggregate, indent=1), out_dir)
    assert_no_machine_path(payload)
    json_path.write_text(payload, encoding="utf-8")
    print(f"ecrit {json_path}")
    print(json.dumps(verdict, indent=1))
    return 0


def main() -> int:
    # `RawDescriptionHelpFormatter` : la docstring garde sa mise en forme
    # (titres et separateurs) au lieu d'etre reecrite en un seul paragraphe
    # illisible par argparse.
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    sub = parser.add_subparsers(dest="command", required=True)

    run_parser = sub.add_parser("run", help="mesure les variantes et ecrit l'agregat")
    run_parser.add_argument("--out-dir", required=True)
    run_parser.add_argument("--json", required=True)
    run_parser.add_argument("--n-points", type=int, default=4)

    probe_parser = sub.add_parser("probe", help="sonde le graphe logp noeud par noeud")
    probe_parser.add_argument("--compiledir", required=True)
    probe_parser.add_argument("--out", required=True)
    probe_parser.add_argument("--variant", default="default", choices=sorted(VARIANTS))
    probe_parser.add_argument("--n-points", type=int, default=4)

    args = parser.parse_args()
    if args.command == "run":
        return run(Path(args.out_dir).resolve(), Path(args.json).resolve(), args.n_points)
    return probe(
        Path(args.compiledir).resolve(),
        Path(args.out).resolve(),
        args.variant,
        args.n_points,
    )


if __name__ == "__main__":
    raise SystemExit(main())
