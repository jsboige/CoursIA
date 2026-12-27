"""Lecture partagée et stricte des sélecteurs de bibliothèques Lake."""
from __future__ import annotations

import re
import tomllib
from pathlib import Path
from typing import NamedTuple

Selector = tuple[str, str]


class LakeLib(NamedTuple):
    """Une bibliothèque `lean_lib` : son nom, son `srcDir` et ses sélecteurs.

    `src_dir` est la valeur déclarée par la bibliothèque (chemin relatif au
    lac, séparateur `/`), `None` quand elle n'en déclare pas — la racine du
    lac, le défaut de Lake. Chaque bibliothèque a **sa** racine : le lac
    `nf_bb_lean` porte la bibliothèque amont sous `.lake/upstream/nf185/src`
    et son témoin `NfBb185.lean` à la racine (#27537).
    """

    name: str
    src_dir: str | None
    selectors: list[Selector]


class LakefileError(ValueError):
    """Le lakefile ne peut pas être interprété sans ambiguïté."""


_NAME = r"[A-Za-z0-9_']+(?:\.[A-Za-z0-9_']+)*"
_ITEM = re.compile(rf"(?:\.(one|submodules|andSubmodules)\s+)?`({_NAME}(?:\.[*+])?)")
_HEAD = re.compile(r"\blean_lib\s+(?:«([^»]+)»|([A-Za-z_][\w']*))")
_END = re.compile(r"(?m)^\s*(?:@\[[^\]]+\]\s*)?(?:lean_exe|require|package|script|extern_lib)\b")
_SRCDIR = re.compile(r'\bsrcDir\s*:=\s*"([^"]*)"')
_KINDS = {"one": "one", "submodules": "sub", "andSubmodules": "all"}


def _selector(value: str) -> Selector:
    if not re.fullmatch(rf"{_NAME}(?:\.[*+])?", value):
        raise LakefileError(f"sélecteur non reconnu : {value!r}")
    if value.endswith(".*"):
        return "all", value[:-2]
    if value.endswith(".+"):
        return "sub", value[:-2]
    return "one", value


def _dsl_items(raw: str, path: Path) -> list[Selector]:
    if _ITEM.sub("", raw).strip(" \t\r\n,"):
        raise LakefileError(f"{path} : tableau Lake non reconnu : {raw!r}")
    result = []
    for prefix, name in _ITEM.findall(raw):
        if prefix:
            if name.endswith((".*", ".+")):
                raise LakefileError(f"{path} : glob ambigu : {name}")
            result.append((_KINDS[prefix], name))
        else:
            result.append(_selector(name))
    return result


def _without_comments(text: str, path: Path) -> str:
    """Masque les commentaires Lean imbriqués sans toucher aux chaînes."""
    result: list[str] = []
    depth = 0
    quoted = False
    i = 0
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                result.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                result.append("  ")
                i += 2
            else:
                result.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif quoted:
            result.append(text[i])
            if text[i] == "\\" and i + 1 < len(text):
                result.append(text[i + 1])
                i += 2
            else:
                if text[i] == '"':
                    quoted = False
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            result.append("  ")
            i += 2
        elif text.startswith("--", i):
            end = text.find("\n", i)
            end = len(text) if end < 0 else end
            result.append(" " * (end - i))
            i = end
        else:
            quoted = text[i] == '"'
            result.append(text[i])
            i += 1
    if depth:
        raise LakefileError(f"{path} : commentaire Lean non fermé")
    return "".join(result)


def _dsl(text: str, path: Path) -> list[LakeLib]:
    text = _without_comments(text, path)
    heads = list(_HEAD.finditer(text))
    if len(heads) != len(re.findall(r"\blean_lib\b", text)):
        raise LakefileError(f"{path} : déclaration lean_lib non reconnue")
    result: list[LakeLib] = []
    for i, head in enumerate(heads):
        name = head.group(1) or head.group(2)
        end = heads[i + 1].start() if i + 1 < len(heads) else len(text)
        block = text[head.end():end]
        stop = _END.search(block)
        if stop:
            block = block[:stop.start()]
        match_src = _SRCDIR.search(block)
        src_dir = match_src.group(1) if match_src else None
        values = {}
        for key in ("roots", "globs"):
            clause = re.search(rf"\b{key}\s*:=", block)
            if not clause and re.search(rf"\b{key}\b", block):
                raise LakefileError(f"{path} : `{key}` non reconnu pour {name}")
            if clause:
                match = re.match(r"\s*#\[([^\]]*)\]", block[clause.end():])
                if not match or re.match(r"\s*(?:\+\+|\|>)", block[clause.end() + match.end():]):
                    raise LakefileError(f"{path} : `{key}` non reconnu pour {name}")
                values[key] = _dsl_items(match.group(1), path)
        selectors: list[Selector] = []
        if "roots" in values:
            selectors.extend(values["roots"])
        if "globs" in values:
            selectors.extend(values["globs"])
        if not values:
            selectors.append(("one", name))
        cleaned = src_dir.replace("\\", "/") if src_dir else None
        result.append(LakeLib(name, cleaned or None, selectors))
    return result


def _read_libs(path: Path) -> list[LakeLib]:
    """Les `lean_lib` d'un lakefile, chacune avec son `srcDir` et ses sélecteurs."""
    try:
        text = path.read_text(encoding="utf-8")
        if path.name == "lakefile.lean":
            return _dsl(text, path)
        if path.name != "lakefile.toml":
            raise LakefileError(f"{path} : format inconnu")
        config = tomllib.loads(text)
        libs = config.get("lean_lib", [])
        if not isinstance(libs, list):
            raise LakefileError(f"{path} : lean_lib doit être une liste")
        result: list[LakeLib] = []
        for lib in libs:
            if not isinstance(lib, dict) or not isinstance(lib.get("name"), str):
                raise LakefileError(f"{path} : [[lean_lib]] sans nom")
            src_dir = lib.get("srcDir")
            if src_dir is not None and not isinstance(src_dir, str):
                raise LakefileError(f"{path} : srcDir doit être une chaîne")
            roots = lib.get("roots", [] if "globs" in lib else [lib["name"]])
            globs = lib.get("globs", [])
            selectors: list[Selector] = []
            for key, values in (("roots", roots), ("globs", globs)):
                if not isinstance(values, list) or not all(isinstance(v, str) for v in values):
                    raise LakefileError(f"{path} : {key} doit être une liste de chaînes")
                for value in values:
                    selector = _selector(value)
                    if key == "roots" and selector[0] != "one":
                        raise LakefileError(f"{path} : racine invalide {value!r}")
                    selectors.append(selector)
            cleaned = src_dir.replace("\\", "/") if src_dir else None
            result.append(LakeLib(lib["name"], cleaned or None, selectors))
        return result
    except (OSError, UnicodeError, tomllib.TOMLDecodeError) as exc:
        raise LakefileError(f"{path} : {exc}") from exc


def read_lakefile(path: Path) -> list[Selector]:
    """Lit un lakefile TOML ou le sous-ensemble littéral explicite du DSL Lean."""
    return [selector for lib in _read_libs(path) for selector in lib.selectors]


def lake_libs(lake: Path) -> list[LakeLib]:
    """Les bibliothèques déclarées d'un lake, avec le `srcDir` de chacune."""
    toml, lean = lake / "lakefile.toml", lake / "lakefile.lean"
    if toml.exists() and lean.exists():
        raise LakefileError(f"{lake} : lakefile.toml et lakefile.lean coexistent")
    return _read_libs(toml if toml.exists() else lean)


def lake_selectors(lake: Path) -> list[Selector]:
    return [selector for lib in lake_libs(lake) for selector in lib.selectors]


def selected(module: str, selectors: list[Selector]) -> bool:
    return any((kind in ("one", "all") and module == name) or
               (kind in ("all", "sub") and module.startswith(name + "."))
               for kind, name in selectors)
