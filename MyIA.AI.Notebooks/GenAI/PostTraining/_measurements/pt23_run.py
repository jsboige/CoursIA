"""PT-23 driver : le meme entrainement que PT-18, par modele et par volume.

`pt18_train.main()` porte toute la campagne (boucle, hyperparametres, calibration,
metriques) ; ce pilote ne fait que pointer ses trois constantes de module
(`MODEL_ID`, `REVISION`, `RUNS_DIR`) sur le checkpoint et le repertoire du plan
factoriel, puis lui passe les arguments deja supportes par son CLI (`--max-items`
porte l'axe volume). Aucune ligne de la boucle d'entrainement n'est reecrite.

Usage :
  python pt23_run.py rl_ce 0 --model ml-base
  python pt23_run.py rl_ce 0 --model ml-base --max-items 1400
  python pt23_run.py rl_ce 0 --model mb-large --tag "" --min-free-mib 9000

Ecrit dans <RUNS_ROOT>/<model>/<arm>_seed<seed><tag>/ :
  model.safetensors, metrics.json, train_log.txt (produits par pt18_train.py)
  pt23_meta.json (ecrit ici : modele, revision, volume, device mesure)
"""
import argparse
import datetime as dt
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import torch

import pt18_train
from pt23_common import MODELS, RUNS_ROOT


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("arm")
    ap.add_argument("seed", type=int)
    ap.add_argument("--model", required=True, choices=sorted(MODELS))
    ap.add_argument("--max-items", type=int, default=0, help="0 = jeu complet")
    ap.add_argument("--epochs", type=int, default=4)
    ap.add_argument("--max-steps", type=int, default=0, help="plafond de steps (fumee)")
    ap.add_argument("--tag", default="")
    ap.add_argument("--min-free-mib", type=int, default=6000,
                    help="refus fail-closed si la VRAM libre mesuree est inferieure")
    args = ap.parse_args()

    if not torch.cuda.is_available():
        raise SystemExit("GPU requis (regle F : aucun repli CPU pour ce bras)")
    free_mib, total_mib = (v // 2**20 for v in torch.cuda.mem_get_info(0))
    device_name = torch.cuda.get_device_name(0)
    print(f"device 0 mesure cote torch : {device_name} | libre {free_mib} MiB / {total_mib} MiB")
    if free_mib < args.min_free_mib:
        raise SystemExit(
            f"VRAM libre {free_mib} MiB < plancher {args.min_free_mib} MiB "
            f"({device_name}) : lancement refuse plutot qu'OOM en cours de run"
        )

    model_id, revision = MODELS[args.model]
    pt18_train.MODEL_ID = model_id
    pt18_train.REVISION = revision
    pt18_train.RUNS_DIR = os.path.join(RUNS_ROOT, args.model)

    argv = ["pt18_train.py", args.arm, str(args.seed),
            "--epochs", str(args.epochs), "--tag=" + args.tag]
    if args.max_items:
        argv += ["--max-items", str(args.max_items)]
    if args.max_steps:
        argv += ["--max-steps", str(args.max_steps)]
    print("pt18_train.main " + " ".join(argv[1:]))
    sys.argv = argv
    pt18_train.main()

    out_dir = os.path.join(pt18_train.RUNS_DIR, f"{args.arm}_seed{args.seed}{args.tag}")
    meta = {
        "model_key": args.model,
        "model_id": model_id,
        "revision": revision,
        "arm": args.arm,
        "seed": args.seed,
        "max_items": args.max_items or None,
        "epochs": args.epochs,
        "max_steps": args.max_steps or None,
        "tag": args.tag,
        "device_name": device_name,
        "free_mib_at_launch": free_mib,
        "total_mib": total_mib,
        "finished_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    with open(os.path.join(out_dir, "pt23_meta.json"), "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2)
    print(f"pt23_meta -> {out_dir}/pt23_meta.json")


if __name__ == "__main__":
    main()
