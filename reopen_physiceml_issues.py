#!/usr/bin/env python3
"""Reopen PhysiqueML issues 33835-33841 under the lane GitHub App.

Token is forged in memory (gh_app_failover.forge_app_token) and passed only
via the GH_TOKEN environment of child `gh` processes. Never printed, never
written to disk. Bodies are copied verbatim from the masked-account originals,
plus one provenance footer line.
"""
import json
import os
import subprocess
import sys

sys.path.insert(0, "scripts/ci")
import gh_app_failover  # noqa: E402

OLD = [33835, 33836, 33837, 33838, 33839, 33840, 33841]
REPO = "jsboige/CoursIA"


def run_gh(args, env):
    r = subprocess.run(["gh", "api"] + args, capture_output=True, text=True, env=env)
    if r.returncode != 0:
        raise RuntimeError(f"gh api {args} failed: {r.stderr[:400]}")
    return r.stdout


def main():
    # The public /apps/<slug> endpoint 404s for this App; the deposited
    # fiche carries the numeric id (same source gh_identity uses).
    fiche = json.loads(
        open(".secrets/github-apps/coursia-lane-po-2026.json", encoding="utf-8").read())
    gh_app_failover._fetch_app_id = lambda slug: int(fiche["id"])
    token = gh_app_failover.forge_app_token()
    env = dict(os.environ)
    env["GH_TOKEN"] = token
    # Installation tokens cannot read /user; identity is proven per created
    # issue by its author field below.

    remap = {}
    for old in OLD:
        # App token gets 404 on the masked originals; use the local
        # capture fetched earlier under the machine account.
        src = json.load(open(f".tmp-issue-{old}.json", encoding="utf-8"))
        body = src["body"].rstrip() + (
            f"\n\n---\nRéouvert sous l'application `coursia-lane-po-2026` "
            f"le 24/12, remplace l'issue #{old} ouverte sous le compte "
            f"`myia-po-2026` (liens morts dans le README PhysiqueML). "
            f"Corps repris verbatim de l'original."
        )
        payload = {"title": src["title"], "body": body, "labels": src.get("labels", [])}
        with open(f".tmp-reopen-{old}.json", "w", encoding="utf-8") as fh:
            json.dump(payload, fh, ensure_ascii=False)
        out = run_gh([f"repos/{REPO}/issues", "--input", f".tmp-reopen-{old}.json"], env)
        new = json.loads(out)
        author = new.get("user", {}).get("login", "?")
        print(f"#{old} -> #{new['number']} author={author} body_len={len(new.get('body',''))}")
        if "coursia-lane-po-2026" not in author:
            raise RuntimeError(f"#{new['number']} author is {author}, not the app")
        if len(new.get("body", "")) < 500:
            raise RuntimeError(f"#{new['number']} body suspiciously short")
        remap[str(old)] = new["number"]
        os.remove(f".tmp-reopen-{old}.json")

    with open(".tmp-physiceml-remap.json", "w", encoding="utf-8") as fh:
        json.dump(remap, fh, indent=1)
    print("REMAPPING:", remap)


if __name__ == "__main__":
    main()
