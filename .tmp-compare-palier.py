import json

def load(path):
    txt = open(path, encoding="utf-8").read()
    # Drop the trailing "exit=..." line appended by the shell redirect and
    # any leading stderr warnings (file-not-found notices on stderr).
    txt = txt.rsplit("\nexit=", 1)[0]
    txt = txt[txt.index("{"):]
    return json.loads(txt)

old = load(".tmp-palier-corpus-old.txt")
new = load(".tmp-palier-corpus-new.txt")
print("OLD summary:", old["summary"])
print("NEW summary:", new["summary"])

def key(v):
    return (v["path"].replace("\\", "/"), v["section_title"], v["first_exercise_preview"])

old_set = {key(v) for v in old["paliers_manquants"]}
new_set = {key(v) for v in new["paliers_manquants"]}
print(f"OLD findings: {len(old_set)}  NEW findings: {len(new_set)}")
print(f"REMOVED by fix: {len(old_set - new_set)}")
print(f"ADDED by fix: {len(new_set - old_set)}")
for k in sorted(new_set - old_set):
    print("ADDED:", k)
print("--- REMOVED (grouped by notebook) ---")
from collections import Counter
c = Counter(k[0] for k in old_set - new_set)
for p, n in sorted(c.items()):
    print(f"{n}x {p}")
print("--- STILL FLAGGED (new list) ---")
for k in sorted(new_set):
    print(f"{k[0]} | section={k[1]!r} | {k[2][:90]}")
