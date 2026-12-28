import pathlib

p = pathlib.Path("D:/Dev/CoursIA-act02/scripts/notebook_tools/rust_conformance.d/actuariat-02-fr-quence-s-v-rit-hi-rarchique.yaml")
t = p.read_text(encoding="utf-8")
for v in ["0.05", "0.25", "0.60"]:
    old = "pattern: 'τ réel " + v + r" \| τ appris (\d+\.\d+)'"
    assert old in t, v
    t = t.replace(old, "pattern: 'tau=" + v + r"\s+\|\s+(\d+\.\d+)'")
p.write_text(t, encoding="utf-8")
print("registry ok")
