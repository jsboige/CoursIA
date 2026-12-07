"""PT-23 prep : le meme organe de preparation que PT-18, par modele.

PT-18 a construit ses items avec `pt18_prep.py` fige sur `laya-multilingual`. Le
volet B compare deux encodeurs sur le meme banc : chaque checkpoint a son propre
tokenizer et son propre `rl_agent_config.json`, donc ses propres items. On
n'ecrit pas un second prepare : on appelle `pt18_prep.prepare(model_id,
revision, out_dir)`, qui a ete rendu parametrable sans changer son
comportement par defaut.

Usage :
  python pt23_prep.py                 # les deux modeles
  python pt23_prep.py --model ml-base # un seul
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import pt18_prep
from pt23_common import MODELS, RUNS_ROOT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", choices=sorted(MODELS), action="append")
    args = ap.parse_args()

    keys = args.model or sorted(MODELS)
    for key in keys:
        model_id, revision = MODELS[key]
        out_dir = os.path.join(RUNS_ROOT, key)
        print("=" * 70)
        print(f"{key}: {model_id} @ {revision}")
        pt18_prep.prepare(model_id, revision, out_dir)


if __name__ == "__main__":
    main()
