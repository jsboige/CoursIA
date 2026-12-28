import pathlib, re

p = pathlib.Path("D:/Dev/CoursIA-act02/scripts/notebook_tools/rust_conformance.d/actuariat-02-fr-quence-s-v-rit-hi-rarchique.yaml")
t = p.read_text(encoding="utf-8")
bs = chr(92)
# Construction explicite, sans ambiguite d'echappement :
pat = re.compile(r"pattern: 'τ réel (0" + bs + r"(\d\d)) " + bs + r"\| τ appris \(" + bs + "d" + bs + r"\." + bs + "d" + r"\)'")
def repl(m):
    ve = "0" + bs + m.group(2)
    return "pattern: 'tau=" + ve + bs + r"s+" + bs + r"\|" + bs + r"s+(" + bs + "d+" + bs + r"\." + bs + "d" + r")'"
t2, n = pat.subn(repl, t)
print("remplacements:", n)
assert n == 3, n
p.write_text(t2, encoding="utf-8")
print("registry ok")
