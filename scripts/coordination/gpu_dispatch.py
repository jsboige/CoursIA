#!/usr/bin/env python3
"""Dispatch GPU de la flotte : occupation mesuree dans la duree, plan de routage.

Ce module ne reimplemente ni le registre ni le lanceur :

- l'**etat** des devices appartient a `scripts/coordination/ledger/debt_ledger.py`
  (ledger `gpu-reservation`, reference `jsboige/coursia-gpu-ledger`, branche
  `ops/gpu-ledger`) ;
- l'**admission** d'un lancement appartient a `scripts/ci/gpu_register.py`
  (charge de commit de l'hote < 90 %, marge disque, VRAM libre) et au lanceur
  `scripts/ci/run_guarded.py` ;
- la **preuve** que le run est passe par les trois etages appartient a
  `scripts/ci/gpu_stage_proof.py`.

Ce que ce module ajoute, et qui n'existait nulle part :

1. **L'occupation dans la duree.** Le registre dit *qui tient la carte
   maintenant* ; il ne dit pas *combien de temps la carte a ete tenue*. On
   reconstruit les fenetres `held` -> `released` par device, on prend leur
   **union** (deux fenetres qui se recouvrent ne comptent pas deux fois) et on
   rend un taux par device, par jour, sur la fenetre demandee.

2. **La fraicheur de la preuve.** Une observation vieille de 27 jours dit
   "released" sans dire rien de l'etat du device aujourd'hui. Le registre la
   prend pourtant pour un etat vivant : c'est un **angle mort**, mesure sur la
   flotte (les deux autres machines qui publient n'ont que 2 et 3 observations,
   les dernieres datant de 25 et 27 jours). Un plan de routage qui ignore ce
   fait route a l'aveugle. Ici, la fraicheur est une **porte** : au-dela de
   `--max-evidence-age-hours`, le device n'est pas une cible.

3. **Le plan de routage.** Des jobs declares (JSON) sont associes aux devices
   admissibles, avec pour chaque choix la **raison ecrite** et la commande de
   reservation a executer. Un job qui ne trouve pas de device admissible sort
   avec le motif (pas un silence).

Temoins negatifs (ils sont dans les tests, pas seulement dans la prose) :

- une observation `released` **sans** `held` qui la precede ne compte **aucune**
  occupation : un device qui n'a jamais ete tenu n'a pas de taux qui derive
  d'une liberation ;
- deux fenetres qui se recouvrent ne sont comptees **qu'une fois** ;
- un job dont le besoin de VRAM depasse **tous** les devices sort `NO_DEVICE` ;
- un device dont l'etat est `held`, `stale`, ou sans observation, **n'est jamais**
  une cible de routage.

Usage :

    python scripts/coordination/gpu_dispatch.py occupancy --since 2026-11-01
    python scripts/coordination/gpu_dispatch.py occupancy --since 2026-11-01 --json
    python scripts/coordination/gpu_dispatch.py plan --jobs .tmp/gpu-jobs.json
    python scripts/coordination/gpu_dispatch.py plan --jobs .tmp/gpu-jobs.json --json
"""
from __future__ import annotations

import sys

# Imports relatifs pour le package ; imports directs pour le CLI fichier.
try:
    from .gpu_dispatch_data import *
    from .gpu_dispatch_occupancy import *
    from .gpu_dispatch_planning import *
    from .gpu_dispatch_cli import _apply_fleet, _load_jobs, _load_journals, main
except ImportError:
    from gpu_dispatch_data import *
    from gpu_dispatch_occupancy import *
    from gpu_dispatch_planning import *
    from gpu_dispatch_cli import _apply_fleet, _load_jobs, _load_journals, main

# Les helpers prives ci-dessous etaient aussi utilises par les tests.
try:
    from .gpu_dispatch_data import _git
    from .gpu_dispatch_planning import _device_admissibility
except ImportError:
    from gpu_dispatch_data import _git
    from gpu_dispatch_planning import _device_admissibility

if __name__ == "__main__":
    sys.exit(main())
