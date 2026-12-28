import pathlib

p = pathlib.Path("D:/Dev/CoursIA-act02/scripts/notebook_tools/rust_conformance.d/actuariat-02-fr-quence-s-v-rit-hi-rarchique.yaml")
bs = chr(92)
lines = p.read_text(encoding="utf-8").splitlines(keepends=True)
n = 0
for idx, line in enumerate(lines):
    if "pattern:" in line and "appris" in line:
        # 'τ réel 0\.05 \| τ appris (\d+\.\d+)' -> 'tau=0\.05\s+\|\s+(\d+\.\d+)'
        ver = line.split("réel ", 1)[1].split(" ", 1)[0].replace(bs, "")  # 0.05
        ve = ver.replace(".", bs + ".")
        lines[idx] = "          pattern: 'tau=" + ve + bs + "s+" + bs + "|" + bs + "s+(" + bs + "d+" + bs + "." + bs + "d+)'\n"
        n += 1
assert n == 3, n
p.write_text("".join(lines), encoding="utf-8")
print("registry ok, 3 lignes")
