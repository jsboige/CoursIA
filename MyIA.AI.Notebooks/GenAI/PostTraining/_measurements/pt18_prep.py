"""PT-18 stage 2 prep: build train/eval items for laya-multilingual on typed-decisions.

Faithful adaptation of upstream notebook cell 6 (laya_finetune_typed_decisions_2xT4_kaggle),
switched to the multilingual checkpoint and extended with an eval-items build from the test split.

The build lives in `prepare(model_id, revision, out_dir)` so that the same organ serves
another checkpoint or another output directory (PT-23 factorial on the encoder size).
`python pt18_prep.py` builds the PT-18 artefacts with the PT-18 constants, unchanged.
"""
import json
import os
from collections import Counter

import torch
from datasets import load_dataset
from huggingface_hub import snapshot_download
from laya.agent import _fix_tokenizer_config
from laya.common import QTYPES, build_sequence, render_options
from transformers import AutoTokenizer

from pt_runs_dirs import pt18_runs_dir

MODEL_ID = "convaiinnovations/laya-multilingual"
REVISION = "e4e9ddf21a7b1903b7acffd8814ad4307bf63a67"  # pinned by laya/revisions.py
OUT_DIR = pt18_runs_dir()

TOK = None
CFG = None


def build_training_item(state, q, gold_q):
    t = q["type"]
    crit = q.get("criteria", {})
    if t == "choice":
        keys = list(crit.keys())
        target = [gold_q["probabilities"].get(k, 0.0) for k in keys]
    elif t == "noul":
        target = [gold_q["probabilities"].get("false", 0.5), gold_q["probabilities"].get("true", 0.5)]
    elif t == "score":
        n_levels = len(crit) if isinstance(crit, list) else 4
        target = [gold_q["probabilities"].get(str(i), 0.0) for i in range(n_levels)]
    else:
        return None

    s = sum(target)
    target = [v / s for v in target] if s > 0 else [1.0 / len(target)] * len(target)
    label = target.index(max(target))
    k = len(render_options({"t": t, "crit": crit}))

    seq, markers = build_sequence(TOK, state, {"t": t, "ins": q["instructions"], "crit": crit}, CFG["max_len"], CFG["head_max_len"])
    if len(markers) != k:
        return None
    return {"ids": seq, "markers": markers, "qtype": QTYPES[t], "target": target, "label": label}


def build_split(split_name):
    ds = load_dataset("LocalLLaMA/typed-decisions", "all", split=split_name)
    items, skipped = [], 0
    for row in ds:
        state = json.loads(row["state"])
        questions = json.loads(row["questions"])
        gold = json.loads(row["gold"])
        for qid, q in questions.items():
            if qid in gold:
                it = build_training_item(state, q, gold[qid])
                if it:
                    items.append(it)
                else:
                    skipped += 1
    return items, skipped, len(ds)


def prepare(model_id=MODEL_ID, revision=REVISION, out_dir=OUT_DIR):
    """Build and save <out_dir>/{train,eval}_items.pt for one pinned checkpoint."""
    global TOK, CFG
    model_dir = snapshot_download(model_id, revision=revision)
    _fix_tokenizer_config(model_dir)

    TOK = AutoTokenizer.from_pretrained(os.path.join(model_dir, "tokenizer"))
    with open(os.path.join(model_dir, "rl_agent_config.json")) as f:
        CFG = json.load(f)
    print("model", model_id, "revision", revision)
    print("cfg keys:", sorted(CFG.keys()))
    print("max_len", CFG.get("max_len"), "head_max_len", CFG.get("head_max_len"))

    os.makedirs(out_dir, exist_ok=True)
    train_items, sk_tr, n_tr = build_split("train")
    eval_items, sk_ev, n_ev = build_split("test")

    for name, items in [("train", train_items), ("eval", eval_items)]:
        qt = Counter(i["qtype"] for i in items)
        seq_lens = [len(i["ids"]) for i in items]
        print(f"{name}: {len(items)} items from {n_ev if name=='eval' else n_tr} cases, skipped {sk_ev if name=='eval' else sk_tr}")
        print(f"  qtypes: {dict(qt)}")
        print(f"  seq len: mean {sum(seq_lens)/len(seq_lens):.0f} max {max(seq_lens)}")

    torch.save(train_items, os.path.join(out_dir, "train_items.pt"))
    torch.save(eval_items, os.path.join(out_dir, "eval_items.pt"))
    print("saved to", out_dir)
    return train_items, eval_items


if __name__ == "__main__":
    prepare()
