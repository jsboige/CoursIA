"""PT-23 eval : les pertes par decision de PT-18, par modele et par volume.

`pt18_eval.eval_run` recharge le checkpoint, fait tourner le MEME `eval_items.pt`
dans le MEME ordre deterministe et ecrit `predictions.jsonl` (une ligne par
decision, index d'item) ; c'est ce fichier qui rend les paires appariables pour
Diebold-Mariano. Ce pilote pointe ses constantes de module sur le checkpoint du
plan factoriel et sur son repertoire d'execution.

Usage :
  python pt23_eval.py --model ml-base --arm rl_ce --seeds 0 1 7 42
  python pt23_eval.py --model ml-base --arm rl_ce --seeds 0 --tag -sub1400
"""
import argparse
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import torch

import pt18_eval
from pt23_common import MODELS, RUNS_ROOT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model", required=True, choices=sorted(MODELS))
    ap.add_argument("--arm", default="rl_ce")
    ap.add_argument("--seeds", type=int, nargs="+", default=[0, 1, 7, 42])
    ap.add_argument("--tag", default="")
    args = ap.parse_args()

    if not torch.cuda.is_available():
        raise SystemExit("GPU requis (regle F : aucun repli CPU)")
    device = torch.device("cuda", 0)

    model_id, revision = MODELS[args.model]
    pt18_eval.MODEL_ID = model_id
    pt18_eval.REVISION = revision
    pt18_eval.RUNS_DIR = os.path.join(RUNS_ROOT, args.model)

    done = 0
    for seed in args.seeds:
        if pt18_eval.eval_run(args.arm, seed, device, args.tag):
            done += 1
    print(f"evalue {done}/{len(args.seeds)} execution(s) sur {args.model}")


if __name__ == "__main__":
    main()
