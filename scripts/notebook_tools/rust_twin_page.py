#!/usr/bin/env python3
"""Organe d'assemblage, de registres et de sondes des carnets Rust jumeaux (paquet rust-twin).

Couche CLI/runner : lire et ecrire carnets, registres de paire et de
conformite, jouer les organes de pre-vol (dryrun), sonder les trois cotes
pendant la redaction d'une specification. La logique pure (layout, assemblage,
patchs d'octets, mesures, textes des sorties) vit dans
``rust_twin_page_analyse.py`` et est re-exportee ici ; la machine a etats de
livraison vit dans ``rust_twin_delivery.py`` ; l'execution des carnets reste
un geste du conducteur via le MCP ``jupyter-papermill``.

Une page est decrite par un module de specification (``--spec``) definissant
``SPEC`` (dict) et, selon la phase, ``measures()`` et ``known_difference(nb)`` :
``SPEC["layout"] = "csharp"`` choisit le decoupage, ``overrides[i]`` remplace
la source d'une cellule markdown, ``code_rep`` remplace du code (format
d'origine, #32246).

Usage (depuis la racine du depot) :

    python scripts/notebook_tools/rust_twin_page.py build --wt WT --spec spec.py
    python scripts/notebook_tools/rust_twin_page.py registries --wt WT --spec spec.py
    python scripts/notebook_tools/rust_twin_page.py dryrun --spec spec.py --out DIR
    python scripts/notebook_tools/rust_twin_page.py fence --wt WT --spec spec.py
    python scripts/notebook_tools/rust_twin_page.py check-spec --spec spec.py
    python scripts/notebook_tools/rust_twin_page.py check-identifiers SERIE STEM CARNET [--all]
    python scripts/notebook_tools/rust_twin_page.py compare-sides --series SERIE STEM AMORCE SORTIE
    python scripts/notebook_tools/rust_twin_page.py inspect list|scan|state|am|cs|py ... --series SERIE
    python scripts/notebook_tools/rust_twin_page.py amorce-build CELLS_DIR [--out F]
    python scripts/notebook_tools/rust_twin_page.py amorce-split AMORCE CELLS_DIR [--from K]
    python scripts/notebook_tools/rust_twin_page.py amorce-state AMORCE
    python scripts/notebook_tools/rust_twin_page.py lock --path LOCK [--stale S]
    python scripts/notebook_tools/rust_twin_page.py unlock --path LOCK
"""
from __future__ import annotations

import argparse
import difflib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
# Couche d'analyse pure : tous les noms deplaces restent exposes ici (re-export),
# le comportement observable et la surface publique sont inchanges.
from rust_twin_page_analyse import (  # noqa: E402, F401
    LAYOUT_SUFFIX, WHOLE_CELL, PYTHONIC, NUM, SELF_REFERENCE, SPAN, TOKEN, CODE_NAME, QUALIFIED_PY,
    SKIP_SEGMENT, RECIT, C_SHARP, TEXT_KEYS, LITERAL, layout_of, layout_rel, has_csharp_side,
    cell_text, code_cells, code_indices, facts, execution_evidence, suggested_timeout,
    _head_override_blockquote, head_override, rep, to_lines, assemble, head_cell, _patch_nav_bullets,
    _patch_nav_twin_line, patch_python_nav, patch_readme, patch_pair, _add_known_difference,
    emit_conf, whole, by_side, out_text, side_text, identifier_output_text, symbols, code_names,
    word_in, normalize_output_lines, first_diff, twin_output_text,
)

TOOLS_DIR = Path(__file__).resolve().parent
REPO_ROOT = TOOLS_DIR.parent.parent  # scripts/notebook_tools -> scripts -> racine


# ---------------------------------------------------------------- specifications

def load_spec_module(path: str | Path) -> object:
    """Charge un module de specification de page (SPEC, measures, known_difference).

    Le dossier de l'outil est place en tete de ``sys.path`` avant l'execution du
    module : une specification qui fait ``from rust_twin_page import rep`` obtient
    CE module-ci, pas une copie locale.
    """
    sys.path.insert(0, str(TOOLS_DIR))
    s = importlib.util.spec_from_file_location("page_spec", str(path))
    mod = importlib.util.module_from_spec(s)
    s.loader.exec_module(mod)
    return mod


def load_spec(path: str | Path) -> dict:
    """Rend le dict ``SPEC`` d'un module de specification."""
    return load_spec_module(path).SPEC  # type: ignore[attr-defined]


# ------------------------------------------------------------------ carnets

def nb_load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


# ------------------------------------------------------------------ construction d'une page

def build(wt: Path, spec: dict, repo: Path = REPO_ROOT) -> dict:
    """Assemble le carnet Rust dans le worktree, patche la navigation Python et le README.

    Rend le carnet assemble. L'execution du carnet est un geste ulterieur du
    conducteur (MCP ``jupyter-papermill``) ; les sorties de l'amorce servent
    d'attente provisoire jusqu'a cette execution.
    """
    am_nb = nb_load(repo / spec["amorce"])
    py_rel = f"{spec['series']}/{spec['stem']}-Python.ipynb"
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    py_raw = (wt / py_rel).read_bytes()
    lay_nb = nb_load(wt / layout_rel(spec))
    overrides = head_cell(spec, lay_nb, dict(spec.get("overrides", {})))
    nb = assemble(lay_nb, am_nb, overrides, spec.get("code_rep"))
    (wt / rs_rel).write_bytes((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
    (wt / py_rel).write_bytes(patch_python_nav(py_raw, spec["stem"], spec.get("py_nav_label", "jumeau Rust"),
                                               spec.get("py_nav_bullet")))
    readme = wt / spec["series"] / "README.md"
    readme.write_bytes(patch_readme(readme.read_bytes(), spec["stem"], spec.get("readme_label", "Rust")))
    fence_twins(wt, spec)
    print(f"build OK : {rs_rel} ({len(nb['cells'])} cellules, {len(code_cells(nb))} code), "
          f"nav Python, README ; overrides = {sorted(overrides)}")
    return nb


def patch_fence(raw: bytes, prefixes: list) -> tuple[bytes, int]:
    """Type `text` the bare fenced blocks whose first content line starts with one of `prefixes` (raw bytes).

    Un bloc-diagramme en fence nue est lu comme du code par le scanner enrich-quality ; `text` dit ce
    qu'il est. Octets sinon conserves a l'identique (fichier reserialise ni reordonne).
    """
    lines = raw.split(b"\n")
    n = 0
    for k in range(len(lines) - 1):
        s = lines[k].strip()
        if s not in (b'"```",', b'"```\\n",'):
            continue
        nxt = lines[k + 1].strip()
        if any(nxt.startswith(('"' + p).encode("utf-8")) for p in prefixes):
            indent = lines[k][: len(lines[k]) - len(lines[k].lstrip())]
            tail = b"\\n" if s.endswith(b"\\n\",") else b""
            lines[k] = indent + b'"```text' + tail + b'",'
            n += 1
    return b"\n".join(lines), n


def fence_twins(wt: Path, spec: dict) -> int:
    """Apply the fence typing of the spec to BOTH twins of the worktree (idempotent: bare fences only)."""
    prefixes = spec.get("fences") or []
    total = 0
    for rel in (f"{spec['series']}/{spec['stem']}-Rust.ipynb", f"{spec['series']}/{spec['stem']}-Python.ipynb"):
        f = wt / rel
        new, n = patch_fence(f.read_bytes(), prefixes)
        if n:
            f.write_bytes(new)
        total += n
    return total


def registries(wt: Path, spec: dict, spec_module: object) -> None:
    """Ecrit le registre de paire (cle rust + difference connue) et l'entree de conformite."""
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    nb = nb_load(wt / rs_rel)
    pair = wt / spec["pair_rel"]
    pair.write_bytes(patch_pair(pair.read_bytes(), rs_rel, spec_module.known_difference(nb),
                                 spec.get("engines_rust")))
    conf = wt / spec["conf_rel"]
    measures = spec_module.measures()
    # Le dossier du registre de conformite peut manquer dans le worktree (copie d'essai,
    # arbre sans le dossier suivi) : on le cree au lieu d'echouer sur le parent absent.
    conf.parent.mkdir(parents=True, exist_ok=True)
    conf.write_bytes(emit_conf(spec, measures).encode("utf-8"))
    print(f"registries OK : {spec['pair_rel']} (cle rust + 1 difference connue), "
          f"{spec['conf_rel']} ({len(measures)} mesures)")


# ------------------------------------------------------------------ dryrun (pre-vol)

def _organ_runner_default(cmd: list[str], cwd: Path) -> tuple[int, str]:
    r = subprocess.run(cmd, capture_output=True, text=True, encoding="utf-8", errors="replace", cwd=str(cwd))
    return r.returncode, (r.stdout + r.stderr)


def dryrun(repo: Path, spec_module: object, out: Path,
           organ_runner=None) -> int:
    """Assemble from the amorce into a scratch root and run the two organs there (no repo write).

    `organ_runner` : callable ``(cmd, cwd) -> (exit_code, sortie combinee)`` ; par defaut un
    ``subprocess`` reel. Les organes invoques sont ceux du depot passe par ``repo`` :
    ``check_rust_notebook_contract.py`` puis ``check_rust_conformance.py``.
    Rend 0 si les deux organes passent (rapport ``dryrun_report.txt`` a la racine mere de ``out``).
    """
    runner = organ_runner or _organ_runner_default
    spec = spec_module.SPEC
    am_nb = nb_load(repo / spec["amorce"])
    py_rel = f"{spec['series']}/{spec['stem']}-Python.ipynb"
    rs_rel = f"{spec['series']}/{spec['stem']}-Rust.ipynb"
    py_raw = (repo / py_rel).read_bytes()
    lay_nb = nb_load(repo / layout_rel(spec))
    overrides = head_cell(spec, lay_nb, dict(spec.get("overrides", {})))
    nb = assemble(lay_nb, am_nb, overrides, spec.get("code_rep"))
    if out.exists():
        shutil.rmtree(out)
    (out / rs_rel).parent.mkdir(parents=True)
    (out / rs_rel).write_bytes((json.dumps(nb, indent=1, ensure_ascii=False) + "\n").encode("utf-8"))
    (out / py_rel).write_bytes(py_raw)
    conf_dir = out / "conf"
    conf_dir.mkdir()
    measures = spec_module.measures()
    (conf_dir / Path(spec["conf_rel"]).name).write_bytes(emit_conf(spec, measures).encode("utf-8"))
    if has_csharp_side(spec, measures):  # l'organe ne charge que les fichiers declares a l'entree
        (out / f"{spec['series']}/{spec['stem']}-CSharp.ipynb").write_bytes(
            (repo / f"{spec['series']}/{spec['stem']}-CSharp.ipynb").read_bytes())
    py_nav = patch_python_nav(py_raw, spec["stem"], spec.get("py_nav_label", "jumeau Rust"),
                              spec.get("py_nav_bullet"))
    readme = patch_readme((repo / spec["series"] / "README.md").read_bytes(), spec["stem"], spec.get("readme_label", "Rust"))
    (out / spec["series"] / "README.md").write_bytes(readme)
    (out / py_rel).write_bytes(py_nav)

    lines = [f"cellules : {len(nb['cells'])} ({len(code_cells(nb))} code aux indices {code_cells(nb)})",
             f"layout : {layout_of(spec)} ; overrides : {sorted(overrides)}",
             f"mesures : {len(measures)}"]
    bad = 0
    for idx, c in enumerate(lay_nb["cells"]):
        if c["cell_type"] == "markdown" and idx not in overrides:
            hits = [l.strip()[:150] for l in cell_text(c).split("\n") if PYTHONIC.search(l)]
            if hits:
                lines.append(f"AVERDISSEMENT md[{idx}] non surchargee, termes a examiner :")
                lines += [f"    {h}" for h in hits]
    kd = spec_module.known_difference(nb)
    assert isinstance(kd, str) and len(kd) > 200, "known_difference(nb) doit rendre un texte"
    lines.append(f"known_difference : {len(kd)} caracteres")
    script = repo / "scripts/notebook_tools"
    for label, cmd in (
        ("contrat", [sys.executable, f"{script}/check_rust_notebook_contract.py", str(out / rs_rel)]),
        ("conformite", [sys.executable, f"{script}/check_rust_conformance.py", "--registry", str(conf_dir),
                        "--repo-root", str(out), "--entry", Path(spec["conf_rel"]).name]),
    ):
        rc, text = runner(cmd, repo)
        text = text.rstrip()
        lines.append(f"--- {label} : exit={rc}")
        lines += [f"    {l[:300]}" for l in text.split("\n")[-25:]]
        if rc != 0:
            bad += 1
    lines.append("DRYRUN OK" if bad == 0 else f"DRYRUN KO ({bad} organe(s) en echec)")
    (out.parent / "dryrun_report.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0 if bad == 0 else 1


# ------------------------------------------------------------------ amorce

def build_amorce(cells_dir: Path, out: Path | None = None) -> dict:
    """Construit l'amorce d'une page depuis un dossier ``cells/`` (00.md puis 01.rs .. NN.rs).

    Ecrit le carnet amorce SOURCE (sans sorties) a executer en place sous le noyau Rust.
    La source doit rester du Rust valide pour le noyau evcxr. Rend les faits du carnet ecrit.
    """
    if out is None:
        out = cells_dir.parent / "amorce.ipynb"
    files = sorted(cells_dir.iterdir(), key=lambda p: p.name)
    names = [p.name for p in files]
    assert names and names[0] == "00.md", names
    rest = names[1:]
    assert all(re.fullmatch(r"\d{2}\.rs", n) for n in rest), names
    assert rest == [f"{i:02d}.rs" for i in range(1, len(rest) + 1)], names
    cells: list[tuple[str, str]] = []
    for p in files:
        ct = "markdown" if p.suffix == ".md" else "code"
        src = p.read_text(encoding="utf-8").replace("\r\n", "\n").strip("\n")
        assert "```" not in src, p.name
        cells.append((ct, src))
    key = cells_dir.parent.name
    nb = {
        "cells": [
            {
                "cell_type": ct,
                "metadata": {},
                "id": f"am{key}-{k:02d}"[:60],
                **({"source": src} if ct == "markdown"
                   else {"source": src, "execution_count": None, "outputs": []}),
            }
            for k, (ct, src) in enumerate(cells)
        ],
        "metadata": {
            "kernelspec": {"display_name": "Rust", "language": "rust", "name": "rust"},
            "language_info": {"name": "rust"},
        },
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    out.write_text(json.dumps(nb, ensure_ascii=False, indent=1), encoding="utf-8")
    print(f"ecrit {out.name} : {len(cells)} cellules ({len(rest)} code), {out.stat().st_size} octets")
    for k, (ct, src) in enumerate(cells):
        print(f"  {k:02d} {ct:8s} {len(src.splitlines()):4d} lignes {len(src):6d} car.")
    return {"notebook": out, "cells": len(cells), "code_cells": len(rest)}


def split_amorce(amorce_path: Path, cells_dir: Path, upto: int | None = None) -> int:
    """Decoupe une amorce executee en cellules source (00.md puis 01.rs .. NN.rs).

    Refuse d'ecraser un dossier cells/ deja present. ``upto`` : ne copie que les rangs
    0 a ``upto - 1`` (les suivants sont a reecrire).
    """
    if cells_dir.exists():
        sys.exit(f"REFUS : {cells_dir} existe deja")
    nb = nb_load(amorce_path)
    code = [c for c in nb["cells"] if c["cell_type"] == "code"]
    if upto is not None:
        code = code[:upto]
    cells_dir.mkdir(parents=True)
    (cells_dir / "00.md").write_text(f"# amorce {cells_dir.parent.name} (cellules de code du jumeau Rust, dans l'ordre du carnet)\n",
                                     encoding="utf-8")
    for k, c in enumerate(code, 1):
        src = "".join(c["source"]).replace("\r\n", "\n").strip("\n")
        if "```" in src:
            sys.exit(f"REFUS : fence dans la cellule {c.get('execution_count')} (rang {k - 1})")
        (cells_dir / f"{k:02d}.rs").write_text(src + "\n", encoding="utf-8")
    total = sum(1 for c in nb["cells"] if c["cell_type"] == "code")
    print(f"ecrit {cells_dir} : 00.md + {len(code)} cellules .rs (amorce : {total} cellules de code)")
    return 0


def amorce_state(amorce_path: Path) -> dict:
    """Releve de l'amorce executee : cellules de code, non executees, sorties en erreur, durees.

    C'est le controle a jouer apres le geste d'execution MCP de l'amorce, avant d'ecrire
    la specification qui la cite.
    """
    nb = nb_load(amorce_path)
    code = [c for c in nb["cells"] if c["cell_type"] == "code"]
    errs = sum(1 for c in code for o in c.get("outputs", []) if o.get("output_type") == "error")
    unexec = sum(1 for c in code if c.get("execution_count") is None)
    durs = [(c.get("metadata") or {}).get("papermill", {}).get("duration") for c in code]
    return {"code_cells": len(code), "unexecuted": unexec, "errors": errs, "durations": durs}


# ------------------------------------------------------------------ verrou d'execution

def acquire_lock(lock: Path, stale_after: float = 3600.0, poll: float = 15.0) -> float:
    """Prend le verrou d'execution Rust du siege (un seul evcxr a la fois).

    Un verrou de plus de ``stale_after`` secondes est considere perdu et remplace.
    Rend le temps d'attente (0 si le verrou etait libre). Le verrou entoure le geste
    d'execution MCP du conducteur, qui ne sait pas se sequencer tout seul.
    """
    waited = 0
    while True:
        try:
            fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        except FileExistsError:
            try:
                age = time.time() - lock.stat().st_mtime
            except OSError:
                continue
            if age > stale_after:
                print(f"verou perdu ({age:.0f} s) : remplace")
                try:
                    lock.unlink()
                except OSError:
                    pass
                continue
            if waited % 300 == 0:
                print(f"attente du verou d'execution ({waited:.0f} s)", flush=True)
            time.sleep(poll)
            waited += poll
            continue
        os.write(fd, f"{os.getpid()} {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\n".encode())
        os.close(fd)
        if waited:
            print(f"verou pris apres {waited:.0f} s d'attente")
        return waited


def release_lock(lock: Path) -> None:
    """Libere le verrou d'execution (silencieux si deja parti)."""
    try:
        lock.unlink()
    except OSError:
        pass


# ------------------------------------------------------------------ sondes de redaction

def check_spec(repo: Path, spec_path: Path, report: list[str] | None = None) -> int:
    """Controle mecanique d'une specification de page avant livraison (aide, pas preuve).

    Pour chaque remplacement (ancien -> nouveau) passe par ``rep`` : les nombres du texte NOUVEAU doivent
    se retrouver dans les sorties ou les sources du cote Rust ; ceux du texte ANCIEN dans les sorties ou
    les sources du cote Python (ou C# si layout csharp). Affiche aussi les cellules surchargees, les
    mesures declarees absentes, les identifiants dupliques et les nombres perimes. Rend 0 (aide).
    """
    lines = report if report is not None else []
    rep_log: list[tuple[str, str]] = []
    spec_module = load_spec_module(spec_path)
    spec = spec_module.SPEC
    py_rel = f"{spec['series']}/{spec['stem']}-Python.ipynb"
    py_nb = nb_load(repo / py_rel)
    lay_rel = layout_rel(spec)
    lay_nb = py_nb if lay_rel == py_rel else nb_load(repo / lay_rel)
    lay_name = "C#" if lay_rel != py_rel else "Python"
    am_nb = nb_load(repo / spec["amorce"])
    nb = assemble(lay_nb, am_nb, dict(spec.get("overrides", {})), spec.get("code_rep"), rep_log=rep_log)
    rust_text = side_text(nb)
    lay_text = side_text(lay_nb)

    def norm(tok: str) -> str:
        return tok.replace(",", ".")

    lines.append(f"== {spec_path.stem} : layout {lay_name} ; {len(rep_log)} remplacements interceptes ; "
                 f"overrides = {sorted(spec.get('overrides', {}))}")
    for old, new in rep_log:
        for label, text, side in (("NOUVEAU", new, rust_text), ("ANCIEN", old, lay_text)):
            miss = []
            for tok in NUM.findall(text):
                t = norm(tok)
                if "." in t or len(t) >= 2:
                    if t not in side and tok not in side:
                        miss.append(tok)
            if miss:
                lines.append(f"  {label} nombres non trouves cote {'Rust' if side is rust_text else lay_name} {miss} : {text[:110]!r}")

    measures = spec_module.measures()
    books = {"rust": nb, "python": py_nb, "csharp": lay_nb if lay_name == "C#" else None}
    for meas in measures:
        for side, s_ in (meas.get("sides") or {}).items():
            if s_.get("absent") and "cell" not in s_:
                lines.append(f"  MESURE {meas['id']} : cote {side} declare ABSENT ({s_['absent'][:70]})")
            elif s_.get("cell") is not None:
                book = books.get(side)
                if book is None:
                    lines.append(f"  MESURE {meas['id']} : cote {side} vise la cellule {s_['cell']} (cote sans carnet de layout)")
                elif int(s_["cell"]) not in code_cells(book):
                    lines.append(f"  MESURE {meas['id']} : cote {side} vise la cellule {s_['cell']} (pas du code)")
        if float(meas.get("tolerance") or 0) > 0:
            lines.append(f"  MESURE {meas['id']} : tolerance {meas['tolerance']}")
    ids = [x["id"] for x in measures]
    dup = sorted({i for i in ids if ids.count(i) > 1})
    lines.append(f"mesures : {len(measures)} ; identifiants dupliques : {dup}")

    # Nombres perimes : une cellule markdown NON surchargee du jumeau Rust cite un nombre present
    # dans les sorties du jumeau de layout et absent des sorties Rust.
    code_idx = code_cells(nb)
    lay_code = code_cells(lay_nb)
    lay_out = "\n".join(out_text(lay_nb["cells"][i]) for i in lay_code)
    rust_out = "\n".join(out_text(nb["cells"][i]) for i in code_idx)

    def forms(tok: str) -> tuple[str, ...]:
        return (tok, tok.replace(",", "."), tok.replace(".", ","))

    stale = 0
    for i, c in enumerate(nb["cells"]):
        if c["cell_type"] != "markdown" or i in spec.get("overrides", {}):
            continue
        text = cell_text(c)
        miss = [t for t in NUM.findall(text)
                if ("." in t or "," in t or len(t) >= 2)
                and any(f in lay_out for f in forms(t))
                and not any(f in rust_out for f in forms(t))]
        if miss:
            stale += len(miss)
            lines.append(f"  PERIME ? md[{i}] nombres des sorties {lay_name} absents des sorties Rust {miss[:12]}")
    lines.append(f"nombres périmés candidats (markdown non surcharge) : {stale}")
    for name in ("commit_title", "one_line", "markdown_note", "attestation_reason"):
        lines.append(f"{name} : {spec.get(name)!r}"[:230])
    if report is None:
        print("\n".join(lines))
    return 0


# ------------------------------------------------------------------ controle des identifiants
def check_identifiers(series_dir: Path, stem: str, rust_path: Path, everything: bool = False,
                      report: list[str] | None = None) -> int:
    """Controle mecanique d'un carnet Rust assemble sur le decoupage du jumeau C#.

    Quatre verifications, chacune une ligne par finding, puis un compte :

    1. IDENTIFIANT : un nom de code cite entre backticks ou en gras par une cellule markdown du carnet
       Rust (par defaut seules les cellules dont le texte differe du jumeau C# ; ``everything`` pour
       toutes), present dans le CODE du jumeau C# et absent du CODE du carnet Rust : c'est un nom C#
       que le markdown cite a la place du nom Rust.
    2. C_SHARP_NOM_SORTIE : meme test sur les SORTIES du carnet Rust : un libelle imprime par le Rust
       recopie le nom d'un appel C# alors que le code Rust appelle autre chose.
    3. RECIT : un marqueur de recit de processus (numero d'issue ou de PR, nom de machine ou de lane)
       dans une source ou une sortie du carnet Rust.
    4. C_SHARP_SORTIE : une sortie du carnet Rust qui nomme le C# ou .NET.

    Exit 1 des qu'il y a un finding. L'organe ne corrige rien : il nomme.
    """
    lines = report if report is not None else []
    cs = nb_load(series_dir / f"{stem}-CSharp.ipynb")
    rs = nb_load(rust_path)
    cs_code = symbols("\n".join(cell_text(c) for c in cs["cells"] if c["cell_type"] == "code"))
    rs_code = symbols("\n".join(cell_text(c) for c in rs["cells"] if c["cell_type"] == "code"))
    # Corpus Python : consultatif seulement (un nom Python cite pour parler du carnet Python est legitime).
    py_path = series_dir / f"{stem}-Python.ipynb"
    py_code = ""
    if py_path.exists():
        py = nb_load(py_path)
        py_code = symbols("\n".join(cell_text(c) for c in py["cells"] if c["cell_type"] == "code"))
        py_code = re.sub(r"#[^\n]*", " ", py_code)
    if len(cs["cells"]) != len(rs["cells"]):
        lines.append(f"NB : {len(cs['cells'])} cellules cote C#, {len(rs['cells'])} cote Rust")
    findings: list[str] = []
    advisory: list[str] = []

    # 1. Identifiants C# cites par le markdown Rust.
    seen: set[tuple[int, str]] = set()
    n_md = 0
    for i, cell in enumerate(rs["cells"]):
        if cell["cell_type"] != "markdown":
            continue
        src = cell_text(cell)
        ref = cell_text(cs["cells"][i]) if i < len(cs["cells"]) else None
        if not everything and ref is not None and src == ref:
            continue
        n_md += 1
        for m in SPAN.finditer(src):
            span = m.group(1) or m.group(2) or ""
            for segment in re.split(r"[\s,;:|]+", span):
                if SKIP_SEGMENT.search(segment) or QUALIFIED_PY.search(segment):
                    continue
                for tok in TOKEN.findall(segment):
                    if not CODE_NAME.search(tok[1:]) or (i, tok) in seen:
                        continue
                    seen.add((i, tok))
                    if word_in(tok, rs_code):
                        continue
                    if word_in(tok, cs_code):
                        findings.append(f"IDENTIFIANT | md[{i}] | {tok} | nom du code C#, absent du code Rust")
                    elif word_in(tok, py_code):
                        advisory.append(f"NOM_PYTHON | md[{i}] | {tok} | nom du code Python, absent du code Rust : "
                                        "a examiner (la phrase parle-t-elle du carnet Python ?)")
    lines.append(f"cellules markdown examinees : {n_md}")

    # 2. et 3. et 4. : sorties et sources du carnet Rust.
    for i, cell in enumerate(rs["cells"]):
        if cell["cell_type"] != "code":
            continue
        source = cell_text(cell)
        out = identifier_output_text(cell)
        for tok in sorted(code_names(out)):
            if tok.isupper():  # mot tout en majuscules (verdict imprime), pas un nom d'appel
                continue
            if word_in(tok, cs_code) and not word_in(tok, rs_code):
                findings.append(f"C_SHARP_NOM_SORTIE | cellule {i} | {tok} | nom du code C# dans la sortie, absent du code Rust")
        for where, corpus in (("source", source), ("sortie", out)):
            for m in RECIT.finditer(corpus):
                start = max(0, m.start() - 40)
                findings.append(f"RECIT | cellule {i} {where} | {m.group(0)} | ...{corpus[start:m.end() + 40]!r}")
        for m in C_SHARP.finditer(out):
            start = max(0, m.start() - 50)
            findings.append(f"C_SHARP_SORTIE | cellule {i} | {m.group(0)} | ...{out[start:m.end() + 50]!r}")

    lines.extend(findings)
    lines.extend(advisory)
    lines.append(f"{len(findings)} finding(s) bloquant(s), {len(advisory)} a examiner")
    if report is None:
        print("\n".join(lines))
    return 1 if findings else 0


# ------------------------------------------------------------------ comparaison des cotes

def compare_sides(repo: Path, series: str, stem: str, amorce: Path, out: Path) -> int:
    """Compare les sorties des trois cotes d'une page (lecture seule).

    Pour chaque cellule de code du jumeau C# (indice n, rang k de l'amorce) : sortie C# contre sortie Rust
    (normalisees : CRLF -> LF, espaces de fin de ligne retires), IDENTIQUE ou premiere ligne qui differe ;
    puis la liste des cellules de code du Python avec le nombre de lignes communes (exactes) entre sa sortie
    et celle du Rust, pour reperer les lignes partagees.
    """
    cs, py = nb_load(repo / series / f"{stem}-CSharp.ipynb"), nb_load(repo / series / f"{stem}-Python.ipynb")
    am_code = [c for c in nb_load(repo / amorce)["cells"] if c["cell_type"] == "code"]
    cs_code = code_indices(cs["cells"])
    py_code = code_indices(py["cells"])
    lines: list[str] = [f"# comparaison des sorties de {stem}", ""]
    same: list[int] = []
    diff: list[int] = []
    for k, n in enumerate(cs_code):
        a, b = normalize_output_lines(twin_output_text(cs["cells"][n])), normalize_output_lines(twin_output_text(am_code[k]))
        d = first_diff(a, b)
        (diff if d else same).append(n)
        lines.append(f"## C# {n} / amorce rang {k} : {'IDENTIQUE' if not d else 'DIFFERENT'} "
                     f"({len(a)} et {len(b)} lignes ; C# {len(cs['cells'][n].get('outputs', []))} sorties, "
                     f"Rust {len(am_code[k].get('outputs', []))} sorties)")
        if d:
            lines.append("    " + d.replace("\n", "\n    "))
            ratio = difflib.SequenceMatcher(None, "\n".join(a), "\n".join(b), autojunk=False).ratio()
            lines.append(f"    resemblance : {ratio:.3f}")
    lines += ["", f"identiques ({len(same)}) : {same}", f"differents ({len(diff)}) : {diff}", ""]
    lines.append("## lignes exactement communes entre le Rust (cellule C# n) et le Python")
    for k, n in enumerate(cs_code):
        b = [l for l in normalize_output_lines(twin_output_text(am_code[k])) if l.strip()]
        if not b:
            continue
        best = sorted(((sum(1 for l in b if l in set(normalize_output_lines(twin_output_text(py["cells"][m])))), m) for m in py_code),
                      reverse=True)[:3]
        lines.append(f"    Rust C# {n} : {len(b)} lignes ; Python " +
                     ", ".join(f"{m} ({c} communes)" for c, m in best if c))
    out.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


# ------------------------------------------------------------------ inspection d'une page

def _print_cell(head: str, cell: dict) -> None:
    print(f"=== {head} [{cell['cell_type']}] ===")
    print(cell_text(cell))
    if cell["cell_type"] == "code":
        text = twin_output_text(cell)
        print(f"--- sortie ({len(text.splitlines())} lignes) ---")
        print(text, end="" if text.endswith("\n") or not text else "\n")


def inspect(argv: list[str], repo: Path, series: str) -> int:
    """Sous-commandes de lecture d'une page a jumeaux (redaction d'une specification)."""
    what = argv[0]
    if what == "list":
        stem, amorce = argv[1], argv[2]
        cs, py = nb_load(repo / series / f"{stem}-CSharp.ipynb"), nb_load(repo / series / f"{stem}-Python.ipynb")
        am = nb_load(repo / amorce)
        cs_code, py_code, am_code = code_indices(cs["cells"]), code_indices(py["cells"]), code_indices(am["cells"])
        for side, cells, code in (("cs", cs["cells"], cs_code), ("py", py["cells"], py_code)):
            print(f"{side} : {len(cells)} cellules ; markdown {[i for i, c in enumerate(cells) if c['cell_type'] == 'markdown']} ; "
                  f"code {code}")
        print(f"am : {len(am_code)} cellules code, rangs 0 a {len(am_code) - 1} ; "
              f"correspondance {len(am_code) == len(cs_code)} ; "
              f"le rang k correspond a la cellule C# {cs_code}")
        return 0
    if what == "scan":
        cells = nb_load(repo / series / f"{argv[1]}-CSharp.ipynb")["cells"]
        for idx, c in enumerate(cells):
            if c["cell_type"] != "markdown":
                continue
            hits = [l.strip() for l in cell_text(c).split("\n") if SELF_REFERENCE.search(l)]
            if hits:
                print(f"--- md[{idx}] : {len(hits)} ligne(s) ---")
                for h in hits:
                    print("    " + h)
        return 0
    if what == "state":
        cells = nb_load(repo / argv[1])["cells"]
        for k, i in enumerate(code_indices(cells)):
            c = cells[i]
            dur = (c.get("metadata") or {}).get("papermill", {}).get("duration")
            outs = c.get("outputs", [])
            kinds = sorted({o.get("output_type") for o in outs})
            n = len(twin_output_text(c).splitlines())
            print(f"rang {k} : execution_count={c.get('execution_count')} sorties={len(outs)} {kinds} "
                  f"lignes={n} duree={dur}")
        return 0
    if what == "am":
        # am <amorce> <rang> [<stem>] : le stem, s'il est donne, ajoute l'indice de la cellule C# correspondante
        cells = [c for c in nb_load(repo / argv[1])["cells"] if c["cell_type"] == "code"]
        rang = int(argv[2])
        head = f"am {rang}"
        if len(argv) > 3:
            head += f" -> C# {code_indices(nb_load(repo / series / f'{argv[3]}-CSharp.ipynb')['cells'])[rang]}"
        _print_cell(head, cells[rang])
        return 0
    if what in ("cs", "py"):
        _print_cell(f"{what} {argv[2]}", nb_load(repo / series / f"{argv[1]}-{'CSharp' if what == 'cs' else 'Python'}.ipynb")["cells"][int(argv[2])])
        return 0
    print(__doc__)
    return 2


# ------------------------------------------------------------------ CLI

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        prog="rust_twin_page.py",
        description="Assemblage, registres et sondes des carnets Rust jumeaux (paquet rust-twin).")
    sub = ap.add_subparsers(dest="action", required=True)

    p = sub.add_parser("build", help="assemble le carnet Rust dans le worktree (prepare de rust_twin_delivery)")
    p.add_argument("--wt", default=".", help="racine du worktree")
    p.add_argument("--spec", required=True)
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("registries", help="ecrit registre de paire et entree de conformite (apres execution)")
    p.add_argument("--wt", default=".")
    p.add_argument("--spec", required=True)
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("dryrun", help="assemble dans un dossier de travail et y lance les organes")
    p.add_argument("--spec", required=True)
    p.add_argument("--out", required=True, help="racine de sortie (scratch)")
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("fence", help="typage text des fences declarees, sur les deux jumeaux (idempotent)")
    p.add_argument("--wt", required=True)
    p.add_argument("--spec", required=True)

    p = sub.add_parser("check-spec", help="controle mecanique d'une specification (aide, pas preuve)")
    p.add_argument("--spec", required=True)
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("check-identifiers", help="identifiants C# et recits de processus dans un carnet Rust assemble")
    p.add_argument("serie", help="dossier de la serie (chemin relatif ou absolu)")
    p.add_argument("stem")
    p.add_argument("rust", help="carnet -Rust.ipynb assemble")
    p.add_argument("--all", action="store_true", help="examiner toutes les cellules markdown, meme identiques au C#")

    p = sub.add_parser("compare-sides", help="compare les sorties C#, Rust (amorce) et Python")
    p.add_argument("--series", required=True, help="chemin de la serie dans le depot")
    p.add_argument("stem")
    p.add_argument("amorce", help="chemin de l'amorce executee, relatif au depot")
    p.add_argument("out", help="fichier de sortie du rapport")
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("inspect", help="lecture d'une page a jumeaux (list, scan, state, am, cs, py)")
    p.add_argument("rest", nargs=argparse.REMAINDER)
    p.add_argument("--series", required=True, help="chemin de la serie dans le depot")
    p.add_argument("--repo", default=str(REPO_ROOT))

    p = sub.add_parser("amorce-build", help="construit amorce.ipynb depuis un dossier cells/")
    p.add_argument("cells_dir")
    p.add_argument("--out", default=None, help="carnet a ecrire (defaut : <parent de cells>/amorce.ipynb)")

    p = sub.add_parser("amorce-split", help="decoupe une amorce executee en cellules source")
    p.add_argument("amorce")
    p.add_argument("cells_dir")
    p.add_argument("--from", dest="from_rank", type=int, default=None, metavar="K",
                   help="ne copier que les rangs 0 a K-1")

    p = sub.add_parser("amorce-state", help="releve d'une amorce executee (cellules, erreurs, durees)")
    p.add_argument("amorce")

    p = sub.add_parser("lock", help="prend le verrou d'execution Rust du siege")
    p.add_argument("--path", required=True)
    p.add_argument("--stale", type=float, default=3600.0, help="age d'un verrou perdu (secondes)")
    p.add_argument("--poll", type=float, default=15.0)

    p = sub.add_parser("unlock", help="libere le verrou d'execution Rust du siege")
    p.add_argument("--path", required=True)

    a = ap.parse_args(argv)
    if a.action == "build":
        build(Path(a.wt), load_spec(a.spec), Path(a.repo))
        return 0
    if a.action == "registries":
        spec_module = load_spec_module(a.spec)
        registries(Path(a.wt), spec_module.SPEC, spec_module)
        return 0
    if a.action == "dryrun":
        return dryrun(Path(a.repo), load_spec_module(a.spec), Path(a.out))
    if a.action == "fence":
        n = fence_twins(Path(a.wt), load_spec(a.spec))
        print(f"fences typees text : {n} (deux jumeaux)")
        return 0
    if a.action == "check-spec":
        return check_spec(Path(a.repo), Path(a.spec))
    if a.action == "check-identifiers":
        return check_identifiers(Path(a.serie), a.stem, Path(a.rust), everything=a.all)
    if a.action == "compare-sides":
        return compare_sides(Path(a.repo), a.series, a.stem, Path(a.amorce), Path(a.out))
    if a.action == "inspect":
        if not a.rest:
            print(__doc__)
            return 2
        return inspect(a.rest, Path(a.repo), a.series)
    if a.action == "amorce-build":
        build_amorce(Path(a.cells_dir), Path(a.out) if a.out else None)
        return 0
    if a.action == "amorce-split":
        return split_amorce(Path(a.amorce), Path(a.cells_dir), a.from_rank)
    if a.action == "amorce-state":
        st = amorce_state(Path(a.amorce))
        print(f"cellules de code {st['code_cells']} ; non executees {st['unexecuted']} ; "
              f"sorties d'erreur {st['errors']} ; durees {st['durations']}")
        return 1 if (st["unexecuted"] or st["errors"]) else 0
    if a.action == "lock":
        acquire_lock(Path(a.path), stale_after=a.stale, poll=a.poll)
        return 0
    release_lock(Path(a.path))
    return 0


if __name__ == "__main__":
    sys.exit(main())
