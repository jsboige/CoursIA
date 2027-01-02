"""Enveloppe de commit d'un job qui charge des poids -- derivee, pas devinee.

Le 2027-01-02, le bras 9B de la campagne GRPO (#15293) a rendu `rc=0xC0000005`
au chargement des poids, quatre fois sur cinq, sous un plafond de commit de
32 Gio. La cause a ete mesuree terme par terme :

| Grandeur                                        | Mesure            |
|-------------------------------------------------|-------------------|
| `mmap` **lecture seule** des 17,98 Gio de poids | 0,045 Gio de commit |
| `mmap` **copy-on-write** des memes fichiers       | 18,025 Gio de commit |
| `safetensors.safe_open` (les 4 fichiers)         | 19,497 Gio prive, 0,485 Gio de RSS |
| `import torch` (CPU)                             | 1,471 Gio de commit |

Trois lectures :

1. Un mapping de fichier n'est pas charge dans le commit par lui-meme ; c'est
   le mode **copy-on-write** qui l'est, **en totalite**. `safetensors` passe
   par ce mode : il reserve la taille entiere des poids en commit prive.
2. La charge est **invisible au RSS** : 19,5 Gio de commit pour 0,485 Gio de
   resident. Un lanceur qui ne rend que le RSS ne peut pas dire pourquoi
   l'allocation a echoue.
3. Le plafond qui borne le **commit** (et non le RSS) est donc dimensionne
   sur la **taille des poids**, pas sur la RAM libre de l'hote.

Ce module rend cette enveloppe **calculable** a partir du snapshot present
sur le disque, pour que la valeur passee a `--job-memory-limit-gib` ne soit
plus une estimation recopiee d'un run reussi.

Deux modes, deux ancrages :

- `--from-snapshot` : **borne inferieure** mesuree sur le snapshot (mapping
  copy-on-write + copie transitoire du plus gros tenseur + runtime). Tout
  plafond sous cette borne echoue *certainement*.
- `--from-log` : **pic de commit reellement observe** par le lanceur (la ligne
  `pic de commit du job ...` du journal). C'est la valeur de reference : le
  plafond recommande en decoule.

Usage :
    python estimate_commit_envelope.py --from-snapshot <dossier-snapshot> \\
        [--dtype bfloat16] [--residency diffuse|resident] [--seuil-gib 32]
    python estimate_commit_envelope.py --from-log <journal-du-lanceur> \\
        [--marge-pct 20]

Sortie : un rapport JSON sur stdout ; exit 1 si un seuil fourni est sous la
borne (le seuil est alors insufficient, et le launcher doit refuser).
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import struct
import sys
from pathlib import Path
from typing import Any

GIB = 1024 ** 3

#: Runtime torch mesure le 2027-01-02 sur ai-01 (torch 2.11.0+cu126, CPU) :
#: `import torch` coute 1,471 Gio de commit prive. C'est un **minimum** : la
#: CUDA et le quantizer ajoutent leur propre part, jamais moins.
RUNTIME_TORCH_COMMIT_GIB = 1.471

#: Marge par defaut entre le pic observe et le plafond recommande : le pic
#: monte avec l'etat du cache, la fragmentation et le contexte CUDA, none
#: de ces grandeurs n'etant bornee par le plafond lui-meme.
MARGE_PCT_DEFAUT = 20.0

#: Dtype -> octets par parametre. Le defaut TRL (`float32`) double la copie
#: materialisee par rapport a `bfloat16` : c'est ce qui a fait deborder le
#: chargement 9B sous 32 Gio (PR #36653).
OCTETS_PAR_DTYPE = {
    "bfloat16": 2,
    "float16": 2,
    "float32": 4,
    "float64": 8,
    "int8": 1,
    "uint8": 1,
    "nf4": 0.5,
}

#: Ligne du lanceur qui porte le pic de commit du job (forme mesuree dans
#: `scripts/ci/run_guarded.py`, une decimale) :
#: `pic de commit du job 22.6 GiB / plafond 32.0 GiB (marge 9.4 GiB)`
#: et, quand le job n'a pas de plafond de commit :
#: `pic de commit du job 27.3 GiB (aucun plafond de commit)`
RE_PIC_COMMIT = re.compile(
    r"pic de commit du job\s+(?P<pic>[0-9]+(?:[.,][0-9]+)?)\s*GiB"
    r"(?:\s*/\s*plafond\s+(?P<plafond>[0-9]+(?:[.,][0-9]+)?)\s*GiB)?"
)


def _entete_safetensors(path: Path) -> dict[str, Any]:
    """Lit l'en-tete JSON d'un `.safetensors` sans toucher aux donnees.

    Format : 8 octets little-endian = taille de l'en-tete JSON, puis
    l'en-tete JSON. Les `data_offsets` sont relatifs a la fin de l'en-tete.
    """
    with open(path, "rb") as fh:
        (taille,) = struct.unpack("<Q", fh.read(8))
        brut = fh.read(taille)
    return json.loads(brut.decode("utf-8"))


def _composer_snapshot(snapshot: Path) -> dict[str, Any]:
    """Compose le snapshot : parametres, octets, plus gros tenseur, dtype."""
    fichiers = sorted(snapshot.glob("*.safetensors"))
    if not fichiers:
        raise FileNotFoundError(
            "aucun .safetensors sous %s : le snapshot est-il complet ?" % snapshot
        )
    params = 0
    octets = 0
    plus_gros = {"nom": "", "octets": 0, "forme": [], "dtype": ""}
    for chemin in fichiers:
        entete = _entete_safetensors(chemin)
        for nom, info in entete.items():
            if nom == "__metadata__":
                continue
            n = 1
            for dim in info["shape"]:
                n *= int(dim)
            params += n
            taille = int(info["data_offsets"][1]) - int(info["data_offsets"][0])
            octets += taille
            if taille > plus_gros["octets"]:
                plus_gros = {
                    "nom": nom,
                    "octets": taille,
                    "forme": list(info["shape"]),
                    "dtype": info["dtype"],
                }
    return {
        "fichiers": len(fichiers),
        "octets_sur_disque": sum(os.path.getsize(p) for p in fichiers),
        "params": params,
        "octets_donnees": octets,
        "plus_gros_tenseur": plus_gros,
    }


def _borne_inferieure(composition: dict[str, Any], dtype: str,
                      residency: str) -> dict[str, Any]:
    """Borne inferieure de l'enveloppe de commit, mesuree sur le snapshot.

    - **mapping** : la totalite des poids, chargee en copy-on-write ;
    - **copie transitoire** : la copie qui doit exister le temps du calcul
      (`residency=resident` : tout le modele en copie ; `diffuse` : le plus
      gros tenseur seul, le reste allant sur la carte) ;
    - **runtime** : `import torch`, mesure.
    """
    if dtype not in OCTETS_PAR_DTYPE:
        raise ValueError(
            "dtype inconnu : %r (connus : %s)"
            % (dtype, ", ".join(sorted(OCTETS_PAR_DTYPE)))
        )
    octets_param = OCTETS_PAR_DTYPE[dtype]
    mapping_gib = composition["octets_sur_disque"] / GIB
    if residency == "resident":
        copie_gib = composition["params"] * octets_param / GIB
        nature_copie = "modele entier en copie (le modele reste sur l'hote)"
    else:
        params_plus_gros = 1
        for dim in composition["plus_gros_tenseur"]["forme"]:
            params_plus_gros *= int(dim)
        copie_gib = params_plus_gros * octets_param / GIB
        nature_copie = "plus gros tenseur seul (le reste part sur la carte)"
    terme = mapping_gib + copie_gib + RUNTIME_TORCH_COMMIT_GIB
    return {
        "mapping_gib": round(mapping_gib, 9),
        "copie_transitoire_gib": round(copie_gib, 9),
        "runtime_torch_gib": RUNTIME_TORCH_COMMIT_GIB,
        "borne_inferieure_gib": round(terme, 9),
        "nature_copie": nature_copie,
        "dtype": dtype,
        "residency": residency,
    }


def _pic_de_commit_du_log(chemin: Path) -> dict[str, Any]:
    """Relit le pic de commit mesure par le lanceur dans son journal."""
    texte = chemin.read_text(encoding="utf-8", errors="replace")
    trouve = None
    for ligne in texte.splitlines():
        m = RE_PIC_COMMIT.search(ligne)
        if m:
            plafond = m.group("plafond")
            trouve = {
                "pic_gib": float(m.group("pic").replace(",", ".")),
                "plafond_gib": (
                    float(plafond.replace(",", ".")) if plafond else None
                ),
                "ligne": ligne.strip()[:400],
            }
    if trouve is None:
        raise ValueError(
            "aucune ligne « pic de commit du job » dans %s : le journal est-il "
            "celui d'un lanceur qui rend cette mesure ?" % chemin
        )
    return trouve


def _recommandation(pic_gib: float, marge_pct: float) -> dict[str, Any]:
    plafond = pic_gib * (1.0 + marge_pct / 100.0)
    return {
        "pic_observe_gib": round(pic_gib, 3),
        "marge_pct": marge_pct,
        "plafond_recommande_gib": math.ceil(plafond),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Enveloppe de commit d'un job de chargement de poids.",
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument(
        "--from-snapshot",
        help="dossier du snapshot HF : borne inferieure mesuree sur place",
    )
    source.add_argument(
        "--from-log",
        help="journal d'un lanceur : pic de commit reellement observe",
    )
    parser.add_argument(
        "--dtype", default="bfloat16",
        help="dtype du modele charge (defaut : bfloat16)",
    )
    parser.add_argument(
        "--residency", choices=("diffuse", "resident"), default="diffuse",
        help="ou le modele resident (defaut : diffuse = dispatch sur la carte)",
    )
    parser.add_argument(
        "--seuil-gib", type=float, default=None,
        help="plafond a valider : exit 1 s'il est sous la borne",
    )
    parser.add_argument(
        "--marge-pct", type=float, default=MARGE_PCT_DEFAUT,
        help="marge entre le pic observe et le plafond recommande (defaut : 20)",
    )
    args = parser.parse_args(argv)

    rapport: dict[str, Any] = {
        "source": "snapshot" if args.from_snapshot else "log",
        "marge_pct": args.marge_pct,
    }

    if args.from_snapshot:
        snapshot = Path(args.from_snapshot)
        composition = _composer_snapshot(snapshot)
        rapport["snapshot"] = {
            "chemin": str(snapshot),
            "fichiers": composition["fichiers"],
            "params": composition["params"],
            "go_sur_disque": round(composition["octets_sur_disque"] / GIB, 3),
            "plus_gros_tenseur": {
                "nom": composition["plus_gros_tenseur"]["nom"],
                "go": round(composition["plus_gros_tenseur"]["octets"] / GIB, 3),
                "forme": composition["plus_gros_tenseur"]["forme"],
                "dtype": composition["plus_gros_tenseur"]["dtype"],
            },
        }
        rapport["enveloppe"] = _borne_inferieure(
            composition, args.dtype, args.residency)
        borne = rapport["enveloppe"]["borne_inferieure_gib"]
        rapport["verdict"] = (
            "SUFFISANT" if args.seuil_gib is None or args.seuil_gib >= borne
            else "INSUFFISANT"
        )
        if args.seuil_gib is not None:
            rapport["seuil_gib"] = args.seuil_gib
    else:
        pic = _pic_de_commit_du_log(Path(args.from_log))
        rapport["pic"] = pic
        rapport["enveloppe"] = _recommandation(pic["pic_gib"], args.marge_pct)
        borne = rapport["enveloppe"]["pic_observe_gib"]
        rapport["verdict"] = (
            "SUFFISANT" if args.seuil_gib is None or args.seuil_gib >= borne
            else "INSUFFISANT"
        )
        if args.seuil_gib is not None:
            rapport["seuil_gib"] = args.seuil_gib

    print(json.dumps(rapport, ensure_ascii=False, indent=2))
    return 0 if rapport["verdict"] != "INSUFFISANT" else 1


if __name__ == "__main__":
    raise SystemExit(main())
