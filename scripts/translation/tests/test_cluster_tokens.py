"""Le découpage d'une f-string est le même avant et depuis Python 3.12 (#35372)."""
import sys
import tokenize
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import cluster_tokens as ct  # noqa: E402

TEXTS = {tokenize.STRING, getattr(tokenize, "FSTRING_MIDDLE", tokenize.STRING)}


@pytest.mark.parametrize("src, texts, names", [
    ("x = 'mot'", "'mot'", "x"),
    ("f'{x:>10} é {{mot}} {y:{w}.2f}'", ">10 é {mot} .2f", "x y w"),
    ("""f'{", ".join(f"P{i} libre" for i in range(n))} fin'""", '", "P libre fin', "join i for i in range n"),
    ("""f'{d["cle"]} {a if a != 3 else "zero"}'""", '"cle" "zero"', "d a if a else"),
    ("f'''un\ndeux {x}\ntrois''' + nom", "un\ndeux \ntrois", "x nom"),
    (r"f'{t} \N{DEGREE SIGN} ici'", r" \N{DEGREE SIGN} ici", "t"),
])
def test_une_f_string_se_decoupe_pareil_sous_toutes_les_versions(src, texts, names):
    found = list(ct.code_tokens(src))
    assert "".join(src[a:b] for kind, _, a, b in found if kind in TEXTS).replace("{{", "{").replace("}}", "}") == texts
    assert " ".join(src[a:b] for kind, _, a, b in found if kind == tokenize.NAME) == names


def test_une_conversion_ne_coupe_pas_la_suite():
    found = [t for kind, t, _, _ in ct.code_tokens("f'{valeur!r:>8} puis {reste!s}'") if kind == tokenize.NAME]
    assert [n for n in found if len(n) > 1] == ["valeur", "reste"]
