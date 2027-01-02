#!/usr/bin/env python3
"""Couche d'analyse pure de l'assemblage des carnets Rust jumeaux (paquet rust-twin).

``rust_twin_page.py`` (l'organe) lit les carnets, charge les specifications et
ecrit les fichiers ; ce module-ci ne lit AUCUN disque, ne touche ni reseau, ni
environnement, ni horloge : il recoit des donnees deja lues (dicts de carnet,
octets bruts, chaines) et rend des structures.

Ce qui est decide ici
---------------------
* le layout de reference d'une page et l'en-tete du jumeau Rust ;
* les faits d'un carnet charge : cellules de code, preuve d'execution
  papermill, plafond d'execution conseille ;
* l'assemblage cellule a cellule et ses refus (compte de cellules code,
  types de cellule, remplacement unique via ``rep``) ;
* les patchs d'octets des carnets Python, du README et des registres YAML
  (navigation, cle de paire, difference connue, entree de conformite) ;
* les fabriques de mesures (``whole``, ``by_side``), les textes de sorties et
  les noms de code d'un carnet ;
* les normalisations de comparaison des cotes (lignes, premiere difference).

Ce qui reste dans l'organe
--------------------------
* la lecture et l'ecriture des fichiers (``nb_load``, ``build``, ``dryrun``,
  ``registries``, ``build_amorce``, ``split_amorce``) ;
* le chargement d'un module de specification (``load_spec_module``) ;
* le typage des fences (``patch_fence``, ``fence_twins``) et le verrou
  d'execution (``acquire_lock``, ``release_lock``) ;
* les controles qui lisent le depot (``check_spec``, ``check_identifiers``,
  ``compare_sides``), l'inspection et la ligne de commande.

Un refus de donnee invalide leve ``SystemExit`` ou ``AssertionError``, comme
dans l'organe : ``sys.exit(...)`` y devient ``raise SystemExit(...)``.
"""
from __future__ import annotations

import json
import re
import uuid


# ------------------------------------------------------------------ layout de reference

LAYOUT_SUFFIX = {"python": "Python", "csharp": "CSharp"}
WHOLE_CELL = r"(?s)\A\s*(.*?)\s*\Z"


def layout_of(spec: dict) -> str:
    """Carnet dont le Rust reprend le decoupage : `python` (defaut) ou `csharp` (SPEC["layout"])."""
    lay = spec.get("layout", "python")
    if lay not in LAYOUT_SUFFIX:
        raise SystemExit(f"REFUS : layout inconnu {lay!r} (attendu : python ou csharp)")
    return lay


def layout_rel(spec: dict) -> str:
    return f"{spec['series']}/{spec['stem']}-{LAYOUT_SUFFIX[layout_of(spec)]}.ipynb"


def has_csharp_side(spec: dict, measures: list[dict]) -> bool:
    """Vrai quand l'entree de conformite declare le cote C# : layout C#, ou une mesure a un cote `csharp`."""
    return layout_of(spec) == "csharp" or any("csharp" in (m.get("sides") or {}) for m in measures)


# ------------------------------------------------------------------ faits d'un carnet deja lu

def cell_text(c: dict) -> str:
    return "".join(c["source"])


def code_cells(nb: dict) -> list[int]:
    return [i for i, c in enumerate(nb["cells"]) if c["cell_type"] == "code"]


def code_indices(cells: list[dict]) -> list[int]:
    """Meme calcul que ``code_cells``, sur la liste de cellules seule (sondes)."""
    return [i for i, c in enumerate(cells) if c["cell_type"] == "code"]


def facts(nb: dict) -> tuple[list[int], list[float | None], int]:
    """(indices des cellules code, durees papermill de ces cellules, nombre de sorties en erreur)."""
    code = code_cells(nb)
    durs = [(nb["cells"][i].get("metadata") or {}).get("papermill", {}).get("duration") for i in code]
    errs = sum(1 for i in code for o in nb["cells"][i].get("outputs", []) if o.get("output_type") == "error")
    return code, durs, errs


def execution_evidence(nb: dict) -> bool:
    """Vrai si le carnet porte une execution PAPERMILL (metadata.papermill present).

    Le compte d'execution des cellules ne suffit pas : l'assemblage copie les
    compteurs de l'amorce en attente provisoire. Garde de la frontiere
    prepare / execution : re-assembler un carnet deja execute dans le worktree
    effacerait ses sorties, donc ``prepare`` refuse quand elle est vraie.
    """
    return bool((nb.get("metadata") or {}).get("papermill"))


def suggested_timeout(amorce_nb: dict, spec: dict) -> int:
    """Plafond d'execution du jumeau, calcule des durees de l'amorce.

    Formule d'origine : ``max(120, min(900, 12 * duree_max_amorce), SPEC["timeout"])`` ;
    ``SPEC["timeout"]`` releve le plafond calcule quand la spec annonce un cache
    cargo froid. Sert de timeout conseille pour l'appel MCP du conducteur.
    """
    am_dur = [c.get("metadata", {}).get("papermill", {}).get("duration") or 0 for c in amorce_nb["cells"]]
    return int(max(120, min(900, 12 * max(am_dur)), spec.get("timeout", 0)))


# ------------------------------------------------------------------ assemblage

def _head_override_blockquote(lines: list[str], stem: str) -> str:
    """Variante « blockquote > **Navigation.** » : le bloc porte deja une ligne `**Jumeau C#**`.

    Une ligne `**Jumeau Python**` est ajoutee juste apres, puis la ligne Kernel apres le bloc.
    """
    hits = [k for k, l in enumerate(lines) if "**Jumeau C#" in l]
    assert len(hits) == 1, hits
    assert f"]({stem}-Python.ipynb)" not in "\n".join(lines)
    k_cs = hits[0]
    lines[k_cs + 1:k_cs + 1] = [">", f"> **Jumeau Python** → [{stem}-Python]({stem}-Python.ipynb) — le carnet d'origine, en Python."]
    j = k_cs + 1
    while j + 1 < len(lines) and lines[j + 1].startswith(">"):
        j += 1
    lines[j + 1:j + 1] = ["", "**Kernel** : Rust (evcxr)"]
    return "\n".join(lines)


def head_override(src: str, stem: str, rust_label: str, py_label: str) -> str:
    """Title + navigation + kernel line of the Rust twin, from the Python front cell."""
    lines = src.split("\n")
    assert lines[0].startswith("# "), lines[0]
    if rust_label:
        lines[0] = lines[0] + f" {rust_label}"
    nav = [i for i, l in enumerate(lines) if "**Navigation**" in l]
    if not nav and "**Jumeau C#**" in src:
        return _head_override_blockquote(lines, stem)
    assert len(nav) == 1, nav
    i = nav[0]
    assert f"]({stem}-Python.ipynb)" not in lines[i]
    lines[i] = lines[i] + f" | [{py_label}]({stem}-Python.ipynb)"
    if i + 1 < len(lines) and lines[i + 1] == "":
        lines[i + 2:i + 2] = ["**Kernel** : Rust (evcxr)", ""]
    else:
        lines[i + 1:i + 1] = ["", "**Kernel** : Rust (evcxr)", ""]
    return "\n".join(lines)


def rep(text: str, old: str, new: str) -> str:
    """Remplacement d'une occurrence unique : refuse (assert) toute ambiguite."""
    assert text.count(old) == 1, (text.count(old), old[:60])
    return text.replace(old, new)


def to_lines(text: str) -> list[str]:
    """nbformat convention: every line keeps its newline, the last one has none."""
    return re.findall(r"[^\n]*\n|[^\n]+\Z", text)


def assemble(lay_nb: dict, am_nb: dict, overrides: dict[int, str],
             code_rep: dict[int, list[tuple[str, str]]] | None = None,
             rep_log: list[tuple[str, str]] | None = None) -> dict:
    """Rust twin: cell layout and markdown from the LAYOUT twin (overrides by index), code from the amorce.

    Le carnet de layout est le jumeau Python (defaut) ou le jumeau C# (`SPEC["layout"] = "csharp"`) : le Rust
    reprend ses indices de cellule un pour un. `code_rep` applique a la cellule code d'un rang donne des
    remplacements (ancien -> nouveau, occurrence unique) au source venu de l'amorce -- chemin d'un `:dep`
    relatif au dossier de la serie, par exemple ; les sorties sont alors rafraichies par l'execution reelle.
    `rep_log`, donne, recoit chaque couple (ancien, nouveau) applique : c'est l'interception des
    remplacements dont ``check_spec`` verifie les nombres.
    """
    am_code = [c for c in am_nb["cells"] if c["cell_type"] == "code"]
    lay_code = code_cells(lay_nb)
    if len(lay_code) != len(am_code):
        raise SystemExit(f"REFUS : {len(lay_code)} cellules code du carnet de layout contre {len(am_code)} dans l'amorce")
    ids: set[str] = set()

    def new_id() -> str:
        while True:
            i = uuid.uuid4().hex[:8]
            if i not in ids:
                ids.add(i)
                return i

    cells: list[dict] = []
    k = 0
    for idx, c in enumerate(lay_nb["cells"]):
        if c["cell_type"] == "code":
            s = am_code[k]
            text = cell_text(s)
            for old, new in (code_rep or {}).get(idx, []):
                text = rep(text, old, new)
                if rep_log is not None:
                    rep_log.append((old, new))
            cells.append({
                "cell_type": "code",
                "execution_count": s.get("execution_count"),
                "id": new_id(),
                "metadata": s.get("metadata", {}),
                "outputs": s.get("outputs", []),
                "source": to_lines(text),
            })
            k += 1
        elif c["cell_type"] == "markdown":
            text = overrides.get(idx, cell_text(c))
            cells.append({"cell_type": "markdown", "metadata": {}, "source": to_lines(text), "id": new_id()})
        else:
            raise SystemExit(f"REFUS : type de cellule non prevu a l'index {idx} : {c['cell_type']}")
    meta = dict(am_nb.get("metadata", {}))
    meta.pop("papermill", None)
    return {"cells": cells, "metadata": meta, "nbformat": 4, "nbformat_minor": 5}


def head_cell(spec: dict, lay_nb: dict, overrides: dict[int, str]) -> dict[int, str]:
    """Cellule 0 du Rust : fournie par la spec, sinon fabriquee depuis la cellule 0 du jumeau Python."""
    if 0 in overrides:
        return overrides
    if layout_of(spec) != "python":
        raise SystemExit("REFUS : layout csharp sans overrides[0] -- la cellule 0 du jumeau C# n'a pas la forme "
                 "que head_override sait lire ; la spec doit fournir l'en-tete complet du carnet Rust")
    overrides[0] = head_override(cell_text(lay_nb["cells"][0]), spec["stem"],
                                 spec.get("rust_label", "(jumeau Rust)"), spec.get("py_label", "jumeau Python"))
    return overrides


# ------------------------------------------------------------------ patchs d'octets (carnets, README, registres)

def _patch_nav_bullets(raw: bytes, stem: str, bullet: str | None) -> bytes:
    """Variante « bloc `## Navigation` » (derniere cellule, puces) : ajoute une puce au bloc.

    La puce est `bullet` (format `{stem}`) si la spec la donne ; sinon elle est derivee de la puce
    « Version C# » du meme bloc ; sinon un libelle neutre. Octets du reste conserves a l'identique.
    """
    assert raw.count(b"## Navigation") == 1, raw.count(b"## Navigation")
    lines = raw.split(b"\n")
    h = next(i for i, l in enumerate(lines) if b"## Navigation" in l)
    j = h + 1
    while j < len(lines) and lines[j].strip().startswith(b'"'):
        j += 1
    assert j > h + 1 and lines[j].strip() == b"]", ("fin du bloc source introuvable", lines[j][:80])
    k = j - 1
    last = lines[k].rstrip()
    assert last.endswith(b'"'), last[-40:]
    text = bullet.format(stem=stem) if bullet else None
    if text is None:
        cell = b"\n".join(lines[h:j]).decode("utf-8")
        m = re.search(r'"- ([^"\\]*C#[^"\\]*)\(([^()"]*-CSharp\.ipynb)\)', cell)
        if m:
            text = ("- " + m.group(1).replace("C#", "Rust") + "(" + m.group(2).replace("-CSharp.ipynb", "-Rust.ipynb") + ")")
        else:
            text = f"- Jumeau Rust : [{stem}-Rust.ipynb]({stem}-Rust.ipynb)"
    assert f"]({stem}-Rust.ipynb)".encode("utf-8") not in raw, "lien Rust deja present dans le carnet Python"
    add = json.dumps(text, ensure_ascii=False)[1:-1].encode("utf-8")
    lines[k] = last[:-1] + b"\\n" + add + b'"'
    return b"\n".join(lines)


def _patch_nav_twin_line(raw: bytes, stem: str, bullet: str | None) -> bytes:
    """Variante « blockquote > **Navigation.** » (cellule 0) : le bloc porte une ligne
    `**Jumeau C#**` ; une ligne `**Jumeau Rust**` est ajoutee juste apres (JSON brut).

    `bullet` (format `{stem}`) impose le texte si la spec la donne ; sinon la ligne est derivee
    de la ligne Jumeau C# du meme bloc.
    """
    hit = raw.find(b"**Jumeau C#**")
    assert hit >= 0, "ligne Jumeau C# introuvable"
    assert f"]({stem}-Rust.ipynb)".encode("utf-8") not in raw, "lien Rust deja present dans le carnet Python"
    start = raw.rfind(b"\n", 0, hit) + 1
    end = raw.find(b"\n", hit)
    assert end > start, (start, end)
    line = raw[start:end].strip()
    # Dernier element de la liste source : la ligne n'a pas de virgule finale ; les lignes
    # ajoutees prennent alors la derniere place et la virgule est posee sur celle du C#.
    last = not line.endswith(b'",')
    assert line.endswith(b'"') if last else line.endswith(b'",'), line[-40:]
    # Element non dernier : seule la virgule finale se retire (la quote fermante reste) ;
    # dernier element : la ligne est deja la chaine JSON complete.
    content = json.loads((line if last else line[:-1]).decode("utf-8"))
    assert content.startswith("> "), content[:40]
    if bullet:
        text = bullet.format(stem=stem)
        if not text.startswith("> "):
            text = "> " + text
        if not text.endswith("\n"):
            text += "\n"
    else:
        text = content.replace("C#", "Rust").replace("CSharp", "Rust")
        assert text != content and f"-Rust.ipynb)" in text, text
    add = (b"\n" + b'    ">\\n",\n' + b"    " + json.dumps(text, ensure_ascii=False).encode("utf-8")
           + (b"\n" if last else b",\n"))
    return raw[:end] + (b"," if last else b"") + add + raw[end + 1:]


def patch_python_nav(raw: bytes, stem: str, rust_label: str, bullet: str | None = None) -> bytes:
    """Append the Rust twin link to the navigation of the Python twin (raw bytes, markdown only).

    Trois mises en page : la ligne `**Navigation**` (lien ajoute en fin de ligne), le bloc
    `## Navigation` en puces (une puce de plus) et le blockquote `> **Navigation.**` (une ligne
    Jumeau Rust apres la ligne Jumeau C#).
    """
    hit = raw.find(b"**Navigation**")
    if hit < 0:
        if b"**Jumeau C#**" in raw:
            return _patch_nav_twin_line(raw, stem, bullet)
        return _patch_nav_bullets(raw, stem, bullet)
    start = raw.rfind(b"\n", 0, hit) + 1
    end = raw.find(b'\\n",', start)
    assert end > start
    assert raw[start:end].count(b"\\n") == 0, "saut de ligne interne dans la ligne de navigation"
    add = f" | [{rust_label}]({stem}-Rust.ipynb)".encode("utf-8")
    assert add not in raw
    return raw[:end] + add + raw[end:]


def patch_readme(raw: bytes, stem: str, readme_label: str) -> bytes:
    """Insert the Rust link next to the Python twin's link in the README (raw bytes).

    La ligne du carnet peut etre une ligne de tableau (`|`) ou une puce de
    liste (`- `, `* `, `+ `, eventuellement indentee) : les deux formes
    existent dans le depot (02-ML-Cours contre ML/ApprentissageProfond, #34872).
    """
    text = raw.decode("utf-8")
    lines = text.split("\n")
    link = f"]({stem}-Python.ipynb)"
    hits = [i for i, l in enumerate(lines)
            if link in l and re.match(r"^\s*(\||[-*+]\s)", l)]
    assert hits, hits
    # La ligne du carnet est celle ou le lien vient en premier : une autre ligne
    # (tableau ou puce) peut citer le carnet Python dans sa description.
    i = min(hits, key=lambda k: lines[k].index(link))
    line = lines[i]
    assert f"]({stem}-Rust.ipynb)" not in line
    ms = list(re.finditer(rf"\(({re.escape(stem)}-[A-Za-z0-9]*\.ipynb)\)", line))
    assert ms, line
    pos = ms[-1].end()
    lines[i] = line[:pos] + f" · [{readme_label}]({stem}-Rust.ipynb)" + line[pos:]
    return "\n".join(lines).encode("utf-8")


def patch_pair(raw: bytes, rust_rel: str, entry: str, engines_rust: dict | None = None) -> bytes:
    """Ajoute la cle `rust:` et une difference connue au registre de paire (idempotent).

    L'ancre est la cle de **premier niveau** : le bloc `engines:` porte des cles
    `python:` / `csharp:` du meme nom, plus indentees, que l'ancrage naif
    confondait avec la cle de l'item. Quand le registre porte un bloc `engines:`,
    l'entree `engines.rust` est ajoutee aussi : le schema (#34219) exige un
    moteur et un point d'entree pour chaque cote declare.
    """
    text = raw.decode("utf-8")
    lines = text.split("\n")
    deja_cle = bool(re.search(rf"^\s*rust:\s*{re.escape(rust_rel)}\s*$", text, re.M))
    deja_engines = bool(re.search(r"^\s*rust:\s*\{", text, re.M))
    if deja_cle and (engines_rust is None or deja_engines):
        return raw  # deja patchee (rejeu idempotent)
    if not deja_cle:
        anchor = []
        for key_name in ("csharp", "python"):
            cand = [i for i, l in enumerate(lines) if re.match(rf"^\s*{key_name}:\s*\S", l)]
            if not cand:
                continue
            least = min(len(lines[i]) - len(lines[i].lstrip(" ")) for i in cand)
            top = [i for i in cand if len(lines[i]) - len(lines[i].lstrip(" ")) == least]
            if len(top) == 1:
                anchor = top
                break
        if not anchor:
            # Message explicite plutot qu'une assertion sur une liste vide : un
            # registre sans cote de premier niveau doit nommer la cause (P3-3).
            raise ValueError(
                "patch_pair : aucune cle de premier niveau 'python:' ou 'csharp:' "
                "dans le registre de paire -- l'ancrage de la cle 'rust:' est "
                "impossible ; le registre porte-t-il les deux cotes ?"
            )
        line = lines[anchor[0]]
        indent = len(line) - len(line.lstrip(" "))
        assert not any(re.match(r"^\s*rust:\s*\S", l) for l in lines), "cle rust deja presente sous un autre chemin"
        lines.insert(anchor[0] + 1, " " * indent + f"rust: {rust_rel}")
        text = "\n".join(lines)
    if engines_rust and not deja_engines:
        val = json.dumps(engines_rust, ensure_ascii=False)
        eng = [i for i, l in enumerate(lines) if re.match(r"^\s*engines:\s*$", l)]
        if eng:
            ei = eng[0]
            base = len(lines[ei]) - len(lines[ei].lstrip(" "))
            # L'ancrage de `engines.rust` se LIT sur le bloc `engines:`, il ne se
            # suppose pas a `base + 2` :
            #  - une fiche sur quatre porte ses enfants a six espaces, ou
            #    l'ancrage `base + 2` ne voyait aucune sous-cle et n'ecrivait
            #    pas l'entree en silence (#36429) ;
            #  - trois fiches portent leurs enfants en FORME BLOC (`python:` puis
            #    `engine:` et `entry:` sur les lignes suivantes) : ecrire
            #    l'entree sur la ligne qui suit la cle la glisse DANS ce cote et
            #    rend le registre illisible par YAML (#36429).
            # L'entree se place donc APRES le bloc, a l'indentation de ses
            # enfants directs : l'indentation la plus faible des cles du bloc.
            sub = None
            fin = None
            j = ei + 1
            while j < len(lines):
                l = lines[j]
                if not l.strip():
                    j += 1
                    continue
                indent = len(l) - len(l.lstrip(" "))
                if indent <= base:
                    break
                if re.match(rf"^ {{{indent}}}\w+:", l) and (sub is None or indent < len(sub)):
                    sub = " " * indent
                fin = j
                j += 1
            if fin is not None and sub:
                lines.insert(fin + 1, sub + f"rust: {val}")
    if json.dumps(entry, ensure_ascii=False) in "\n".join(lines):
        return "\n".join(lines).encode("utf-8")
    return _add_known_difference(lines, entry)


def _add_known_difference(lines: list[str], entry: str) -> bytes:
    """Append one item to the `known_differences` list, whatever its indentation or style."""
    item = json.dumps(entry, ensure_ascii=False)
    key = re.compile(r"^(\s*)known_differences:\s*(.*)$")
    hits = [i for i, l in enumerate(lines) if key.match(l)]
    assert len(hits) <= 1, hits
    if not hits:
        at = [i for i, l in enumerate(lines) if re.match(r"^\s*rust:\s*\S", l)]
        assert len(at) == 1, at
        indent = len(lines[at[0]]) - len(lines[at[0]].lstrip(" "))
        lines[at[0] + 1:at[0] + 1] = [" " * indent + "known_differences:", " " * (indent + 2) + "- " + item]
        return "\n".join(lines).encode("utf-8")
    k = hits[0]
    base = len(key.match(lines[k]).group(1))
    rest = key.match(lines[k]).group(2).strip()
    if rest:  # liste en flux (`[]` ou autre) : le bloc est remplace par une liste bloc
        assert rest == "[]", ("known_differences en flux non vide", lines[k])
        lines[k] = " " * base + "known_differences:"
    j = k + 1
    last = None
    item_indent = None
    while j < len(lines):
        stripped = lines[j].lstrip(" ")
        ind = len(lines[j]) - len(stripped)
        if not stripped or stripped.startswith("#"):
            j += 1
            continue
        if stripped.startswith("- ") and ind >= base and item_indent in (None, ind):
            item_indent = ind
            last = j
        elif item_indent is not None and ind > item_indent:
            last = j  # ligne de continuation de l'item precedent
        else:
            break
        j += 1
    new = " " * (item_indent if item_indent is not None else base + 2) + "- " + item
    if last is None:
        lines.insert(k + 1, new)
    else:
        lines.insert(last + 1, new)
    return "\n".join(lines).encode("utf-8")


def emit_conf(spec: dict, measures: list[dict]) -> str:
    """Rend l'entree de registre de conformite (YAML) de la page."""
    def q(s: str) -> str:
        return json.dumps(s, ensure_ascii=False)

    out = [f"- name: {q(spec['conf_name'])}",
           f"  family: {q(spec['conf_family'])}",
           f"  python: {spec['series']}/{spec['stem']}-Python.ipynb",
           f"  rust: {spec['series']}/{spec['stem']}-Rust.ipynb",
           "  measures:"]
    if has_csharp_side(spec, measures):
        out.insert(3, f"  csharp: {spec['series']}/{spec['stem']}-CSharp.ipynb")
    for m in measures:
        out.append(f"    - id: {m['id']}")
        out.append(f"      description: {q(m['description'])}")
        out.append(f"      tolerance: {m.get('tolerance', 0)}")
        sides = m["sides"]
        order = [s for s in ("python", "csharp", "rust") if s in sides]
        ref = m.get("reference", order[0])
        out.append(f"      reference: {ref}")
        out.append("      sides:")
        for s in order:
            out.append(f"        {s}:")
            for k, v in sides[s].items():
                out.append(f"          {k}: {v if isinstance(v, int) else q(v)}")
    return "\n".join(out) + "\n"


# ------------------------------------------------------------------ mesures

def whole(cell: int, mid: str, desc: str, tol: int = 0) -> dict:
    """Mesure de sortie entiere, meme cellule des deux cotes (layout Python)."""
    side = {"cell": cell, "pattern": r"(?s)^(.*)", "transform": "text"}
    return {"id": mid, "description": desc, "tolerance": tol, "reference": "python",
            "sides": {"python": dict(side), "rust": dict(side)}}


def by_side(mid: str, desc: str, *, rs: int, cs: int | None = None, py: int | None = None,
            pattern: str = WHOLE_CELL, transform: str = "text_lf", tol: float = 0,
            rs_pattern: str | None = None, cs_pattern: str | None = None, py_pattern: str | None = None,
            cs_absent: str | None = None, py_absent: str | None = None) -> dict:
    """Mesure a UN RANG DE CELLULE PAR COTE (jumeaux non alignes : layout C#).

    `rs`, `cs`, `py` : rang de la cellule de code, TOUTES CELLULES CONFONDUES, de chaque cote. Un cote sans
    rang et sans motif d'absence est omis. Un cote `*_absent` est declare absent ; si son rang est donne,
    l'organe controle l'absence dans cette cellule (le motif de reference ne doit pas y rendre la meme
    valeur). Reference : `csharp` s'il a un rang, sinon `python`, sinon `rust`.
    """
    sides: dict[str, dict] = {}
    for side, cell, side_pattern, absent in (
        ("python", py, py_pattern, py_absent),
        ("csharp", cs, cs_pattern, cs_absent),
        ("rust", rs, rs_pattern, None),
    ):
        if absent:
            sides[side] = {"absent": absent}
            if cell is not None:
                sides[side]["cell"] = cell
        elif cell is not None:
            sides[side] = {"cell": cell, "pattern": side_pattern or pattern, "transform": transform}
    assert "rust" in sides, mid
    reference = next(s for s in ("csharp", "python", "rust") if "cell" in sides.get(s, {}))
    return {"id": mid, "description": desc, "tolerance": tol, "reference": reference, "sides": sides}


# ------------------------------------------------------------------ vocabulaire des sondes

PYTHONIC = re.compile(
    r"scipy|numpy|\bnp\.|\bPython\b|python|\bdef \w+\(|^import |^from \w+ import|Plotly|matplotlib|"
    r"\bplt\.|pandas|sympy|networkx|itertools|functools|\.append\(|\blambda |\byield |\bself\.|"
    r"__\w+__|\bNone\b|\bBCL\b|\.NET|\bC#\b|CSharp", re.I)


NUM = re.compile(r"\d+(?:[.,]\d+)?")
SELF_REFERENCE = re.compile(
    r"ce (twin|carnet|notebook) C#|twin C#|jumeau C#|en C#|C# |\.NET|\bBCL\b|QuikGraph|QuickGraph|"
    r"Microsoft\.|System\.|carnet C#|version C#", re.I)


# ------------------------------------------------------------------ textes des sorties

def out_text(cell: dict) -> str:
    """Texte des sorties d'une cellule (champ text + text/plain + text/html)."""
    parts = []
    for o in cell.get("outputs", []):
        if "text" in o:
            parts.append("".join(o["text"]))
        if "data" in o:
            for k in ("text/plain", "text/html"):
                if k in o["data"]:
                    parts.append("".join(o["data"][k]))
    return "\n".join(parts)


def side_text(nb: dict) -> str:
    return "\n".join(out_text(c) + "\n" + "".join(c.get("source", [])) for c in nb["cells"])


# ------------------------------------------------------------------ controle des identifiants

SPAN = re.compile(r"`([^`\n]+)`|\*\*([^*\n]+)\*\*")
TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]{2,}")
CODE_NAME = re.compile(r"_|[A-Z]")
QUALIFIED_PY = re.compile(r"(?:nx|np|pd|plt|scipy|z3|pysat|itertools|math|random)\.[A-Za-z_]")
SKIP_SEGMENT = re.compile(r"\.ipynb|/|://|\.\(.*\)")  # chemin, lien, appel
RECIT = re.compile(
    r"\bProng\b|\bMarathon\b|\bEPIC\b|#\d{3,5}\b|\bmyia-[a-z]+-\d+|\bpo-20\d\d\b|"
    r"\bCoursIA-\d\b|\bworktree\b|\bsous-agent\b|\bsubagent\b|\bsonnet\b|\bhaiku\b",
    re.IGNORECASE,
)
C_SHARP = re.compile(r"\bC#\b|\.NET\b|\bNuGet\b")
TEXT_KEYS = ("text/plain", "text/html", "text/markdown", "image/svg+xml")

# Un nom de code compte s'il est defini ou appele : les commentaires et les chaines litterales
# sont retires avant la recherche (un libelle imprime n'est pas un symbole).
LITERAL = re.compile(r'//[^\n]*|@"(?:[^"]|"")*"|\$?"(?:[^"\\\n]|\\.)*"')


def identifier_output_text(cell: dict) -> str:
    """Texte des sorties d'une cellule pour le controle des identifiants (mimes et SVG compris)."""
    parts: list[str] = []
    for o in cell.get("outputs", []):
        if "text" in o:
            parts.append("".join(o["text"]))
        data = o.get("data", {})
        for key in TEXT_KEYS:
            if key in data:
                value = data[key]
                parts.append("".join(value) if isinstance(value, list) else str(value))
    return "\n".join(parts)


def symbols(corpus: str) -> str:
    return LITERAL.sub(" ", corpus)


def code_names(corpus: str) -> set[str]:
    return {t for t in TOKEN.findall(corpus) if CODE_NAME.search(t[1:])}


def word_in(token: str, corpus: str) -> bool:
    return re.search(r"(?<![A-Za-z0-9_])" + re.escape(token) + r"(?![A-Za-z0-9_])", corpus) is not None


# ------------------------------------------------------------------ comparaison des cotes

def normalize_output_lines(text: str) -> list[str]:
    return [l.rstrip() for l in text.replace("\r\n", "\n").split("\n")]


def first_diff(a: list[str], b: list[str]) -> str:
    for i, (x, y) in enumerate(zip(a, b), 1):
        if x != y:
            return f"ligne {i} :\n      C#   : {x[:160]}\n      Rust : {y[:160]}"
    if len(a) != len(b):
        longer, tag = (a, "C#") if len(a) > len(b) else (b, "Rust")
        return f"longueurs differentes ({len(a)} contre {len(b)}) ; ligne {min(len(a), len(b)) + 1} cote {tag} : {longer[min(len(a), len(b))][:160]}"
    return ""


def twin_output_text(cell: dict) -> str:
    """Texte complet d'une cellule de code pour les sondes (sorties, erreurs, cles de mime)."""
    parts: list[str] = []
    for o in cell.get("outputs", []):
        if "text" in o:
            parts.append("".join(o["text"]))
        data = o.get("data") or {}
        if "text/plain" in data:
            parts.append("".join(data["text/plain"]))
        if o.get("output_type") in ("display_data", "execute_result") and not data.get("text/plain"):
            parts.append(f"<sortie {sorted(data)}>\n")
        if o.get("output_type") == "error":
            parts.append(f"<ERREUR {o.get('ename')}: {o.get('evalue')}>\n")
    return "".join(parts).replace("\r\n", "\n")
