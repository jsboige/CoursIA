"""Tests de l'organe des identifiants stables des carnets (#30906, tranche 1).

Fixtures en tmp_path reproduisant les formes mesurees : un carnet sans bloc
coursia, un carnet avec un bloc coursia historique (grain/issue/lane/status,
pas d'id), un carnet ecrit a un pas d'indentation de 1 espace, et des registres
de renommages pour la conservation.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import notebook_ids  # noqa: E402


def _mk_nb(dirpath: Path, name: str, metadata: dict, indent: int = 2) -> Path:
    dirpath.mkdir(parents=True, exist_ok=True)
    p = dirpath / name
    nb = {
        "cells": [{"cell_type": "code", "execution_count": None,
                   "metadata": {}, "outputs": [], "source": "print(1)\n"}],
        "metadata": metadata,
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    p.write_text(json.dumps(nb, indent=indent, ensure_ascii=False), encoding="utf-8")
    return p


# --- preuve d'insertion contigue : new = raw + un bloc, octet par octet ailleurs ---

def _common_prefix(a: str, b: str) -> int:
    n = min(len(a), len(b))
    i = 0
    while i < n and a[i] == b[i]:
        i += 1
    return i


def _common_suffix(a: str, b: str, avoid: int) -> int:
    i = 0
    while (i < (len(a) - avoid) and i < (len(b) - avoid)
           and a[len(a) - 1 - i] == b[len(b) - 1 - i]):
        i += 1
    return i


def assert_single_insertion(raw: str, new: str) -> None:
    p = _common_prefix(raw, new)
    s = _common_suffix(raw, new, p)
    assert new[:p] + new[len(new) - s:] == raw, "new != raw + une insertion contigue"


# --- lecture ---

def test_read_id_present_and_absent(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    with_id = _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-0123456789"}})
    without = _mk_nb(base, "B.ipynb", {"kernelspec": {"name": "python3"}})
    assert notebook_ids.read_id(with_id) == "nb-0123456789"
    assert notebook_ids.read_id(without) is None


# --- frappe ---

def test_generate_id_format_and_uniqueness():
    seen: set[str] = set()
    for _ in range(50):
        ident = notebook_ids.generate_id(seen)
        assert notebook_ids.ID_RE.match(ident)
        assert ident not in seen
        seen.add(ident)


def test_insert_no_coursia_creates_block(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"},
                                  "language_info": {"name": "python"}})
    raw = p.read_text(encoding="utf-8")
    new = notebook_ids.insert_id_into_text(raw, "nb-aaaaaaaaaa")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-aaaaaaaaaa"
    assert parsed["metadata"]["kernelspec"] == {"name": "python3"}  # intact


def test_insert_existing_coursia_adds_id(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"coursia": {"grain": "DEEP/notebook-python",
                                              "issue": 15906,
                                              "lane": "x:CoursIA",
                                              "status": "pedagogical-finite-model"}})
    raw = p.read_text(encoding="utf-8")
    new = notebook_ids.insert_id_into_text(raw, "nb-bbbbbbbbbb")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-bbbbbbbbbb"
    assert parsed["metadata"]["coursia"]["issue"] == 15906  # historique intact
    assert parsed["metadata"]["coursia"]["grain"] == "DEEP/notebook-python"


def test_insert_one_space_indent_detected(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}}, indent=1)
    raw = p.read_text(encoding="utf-8")
    new = notebook_ids.insert_id_into_text(raw, "nb-cccccccccc")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-cccccccccc"


def test_insert_tolerates_nbformat_indent_mismatch(tmp_path):
    # Forme mesuree sur 3D-04/3D-05 : le bloc racine `metadata` est a un espace,
    # un `nbformat` imbrique en a deux. L'ancrage d'alors, sur `nbformat`, ne
    # trouvait aucun `metadata` racine et la frappe echouait ("bloc metadata
    # ... introuvable").
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}}, indent=1)
    raw = p.read_text(encoding="utf-8").replace('\n "nbformat":', '\n  "nbformat":')
    assert '\n  "nbformat":' in raw
    new = notebook_ids.insert_id_into_text(raw, "nb-gggggggggg")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-gggggggggg"
    assert parsed["nbformat"] == 4


def test_insert_metadata_when_papermill_contains_nbformat_keys(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    metadata = {
        "papermill": {"nbformat": 4, "nbformat_minor": 5},
        "kernelspec": {"name": "python3"},
    }
    p = _mk_nb(base, "A.ipynb", metadata)
    raw = p.read_text(encoding="utf-8")
    new = notebook_ids.insert_id_into_text(raw, "nb-gggggggggg")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-gggggggggg"
    assert parsed["metadata"]["papermill"] == metadata["papermill"]


def test_insert_falls_back_when_first_key_indent_differs(tmp_path):
    # L'ancrage sur la premiere cle du document ne trouve rien si cette cle n'a
    # pas l'indentation du bloc `metadata` racine : le repli prend alors le
    # candidat de plus faible indentation, celui de la racine -- jamais celui
    # d'une cellule.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}}, indent=1)
    raw = p.read_text(encoding="utf-8").replace('\n "cells": [', '\n  "cells": [')
    assert '\n  "cells": [' in raw and '\n "cells": [' not in raw
    new = notebook_ids.insert_id_into_text(raw, "nb-hhhhhhhhhh")
    assert_single_insertion(raw, new)
    parsed = json.loads(new)
    assert parsed["metadata"]["coursia"]["id"] == "nb-hhhhhhhhhh"
    assert all("coursia" not in cell["metadata"] for cell in parsed["cells"])


def test_mint_into_file_roundtrip(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}})
    notebook_ids.mint_into_file(p, "nb-dddddddddd")
    assert notebook_ids.read_id(p) == "nb-dddddddddd"
    json.loads(p.read_text(encoding="utf-8"))  # reste un JSON valide


# --- fins de ligne : invariance octet par octet (#31081) ---

def _mk_nb_bytes(dirpath: Path, name: str, metadata: dict, *, newline: str,
                 indent: int = 2) -> Path:
    """Carnet de fixture ecrit en OCTETS avec la fin de ligne demandee.

    `Path.write_text` traduirait `\\n` en `\\r\\n` sous Windows : impossible de
    fabriquer un fixture LF fiable autrement (c'est le defaut mesure en #31081).
    """
    dirpath.mkdir(parents=True, exist_ok=True)
    p = dirpath / name
    nb = {
        "cells": [{"cell_type": "code", "execution_count": None,
                   "metadata": {}, "outputs": [], "source": "print(1)\n"}],
        "metadata": metadata,
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    text = json.dumps(nb, indent=indent, ensure_ascii=False)
    p.write_bytes(text.replace("\n", newline).encode("utf-8"))
    return p


def test_mint_into_file_preserves_lf_bytes(tmp_path):
    # Invariant I1 + eol=lf : sous Windows, `mint --apply` ne doit pas introduire
    # le moindre CR dans un carnet LF (mesure : 1 006 CR avant ce correctif).
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb_bytes(base, "A.ipynb", {"kernelspec": {"name": "python3"}},
                     newline="\n")
    before = p.read_bytes()
    assert b"\r" not in before
    notebook_ids.mint_into_file(p, "nb-eeeeeeeeee")
    after = p.read_bytes()
    assert b"\r" not in after, "mint a introduit un CR dans un carnet LF"
    assert_single_insertion(before.decode("utf-8"), after.decode("utf-8"))
    assert notebook_ids.read_id(p) == "nb-eeeeeeeeee"


def test_mint_into_file_keeps_crlf_file_crlf(tmp_path):
    # Un carnet CRLF (legitime hors depot) garde ses fins de ligne : l'insertion
    # ne cree pas un fichier a fins de ligne mixtes.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb_bytes(base, "A.ipynb", {"kernelspec": {"name": "python3"}},
                     newline="\r\n")
    before = p.read_bytes()
    assert before.count(b"\r\n") > 0
    notebook_ids.mint_into_file(p, "nb-ffffffffff")
    after = p.read_bytes()
    assert after.count(b"\r\n") == after.count(b"\n"), "fins de ligne mixtes"
    assert_single_insertion(before.decode("utf-8"), after.decode("utf-8"))
    assert notebook_ids.read_id(p) == "nb-ffffffffff"


def test_reissue_into_file_preserves_lf_bytes(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb_bytes(base, "copy.ipynb",
                     {"coursia": {"id": "nb-1111111111"}}, newline="\n")
    before = p.read_bytes()
    assert b"\r" not in before
    notebook_ids.reissue_into_file(p, "nb-1111111111", "nb-9999999999")
    after = p.read_bytes()
    assert b"\r" not in after, "reissue a introduit un CR dans un carnet LF"
    assert notebook_ids.read_id(p) == "nb-9999999999"
    assert len(after) == len(before)  # remplacement de meme longueur


def test_mint_dry_run_does_not_write(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}})
    before = p.read_text(encoding="utf-8")
    count, _ = notebook_ids.mint(tmp_path)
    assert count == 1
    assert p.read_text(encoding="utf-8") == before  # dry-run : rien ecrit
    assert notebook_ids.read_id(p) is None


def test_mint_apply_writes_and_is_unique(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"kernelspec": {"name": "python3"}})
    _mk_nb(base, "B.ipynb", {"kernelspec": {"name": "python3"}})
    count, _ = notebook_ids.mint(tmp_path, apply=True)
    assert count == 2
    ids = [notebook_ids.read_id(base / n) for n in ("A.ipynb", "B.ipynb")]
    assert all(notebook_ids.ID_RE.match(i) for i in ids)
    assert len(set(ids)) == 2  # uniques


def test_mint_series_scope_and_exclude(tmp_path):
    s1 = tmp_path / "MyIA.AI.Notebooks" / "S1"
    s2 = tmp_path / "MyIA.AI.Notebooks" / "S2"
    _mk_nb(s1, "A.ipynb", {})
    _mk_nb(s2, "B.ipynb", {})
    count, plan = notebook_ids.mint(tmp_path, series="S1")
    assert count == 1
    assert any("S1/A.ipynb" in line for line in plan)
    count, _ = notebook_ids.mint(tmp_path, series="S1", exclude={"S1/A.ipynb"})
    assert count == 0


def test_mint_series_accepts_repo_root_prefix(tmp_path):
    # Le piège du remède : la forme racine-du-depot (celle que la garde imprime)
    # doit etre acceptee, pas lu comme « 0 carnet ».
    s1 = tmp_path / "MyIA.AI.Notebooks" / "S1"
    _mk_nb(s1, "A.ipynb", {})
    count, plan = notebook_ids.mint(tmp_path, series="MyIA.AI.Notebooks/S1")
    assert count == 1
    assert any("S1/A.ipynb" in line for line in plan)


def test_mint_series_no_match_raises(tmp_path):
    # Un --series qui ne correspond a rien leve, jamais un 0 en silence.
    base = tmp_path / "MyIA.AI.Notebooks" / "S1"
    _mk_nb(base, "A.ipynb", {})
    try:
        notebook_ids.mint(tmp_path, series="S9")
    except ValueError:
        pass
    else:
        raise AssertionError("mint --series sans correspondance ne leve pas")


# --- re-issu (remede du doublon par copie) ---


def test_reissue_replaces_copied_id(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "source.ipynb", {"coursia": {"id": "nb-1111111111"}})
    _mk_nb(base, "copy.ipynb", {"coursia": {"id": "nb-1111111111"}})  # copie
    count, _ = notebook_ids.mint(tmp_path, reissue="S/copy.ipynb", apply=True)
    assert count == 1
    new_id = notebook_ids.read_id(base / "copy.ipynb")
    assert new_id != "nb-1111111111"
    assert notebook_ids.ID_RE.match(new_id)
    assert notebook_ids.read_id(base / "source.ipynb") == "nb-1111111111"  # source intact
    code, failures, _ = notebook_ids.check(tmp_path)
    assert code == 0, failures  # plus de doublon dans l'arbre


def test_reissue_dry_run_does_not_write(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    p = _mk_nb(base, "copy.ipynb", {"coursia": {"id": "nb-1111111111"}})
    before = p.read_text(encoding="utf-8")
    count, _ = notebook_ids.mint(tmp_path, reissue="S/copy.ipynb")  # pas --apply
    assert count == 1
    assert p.read_text(encoding="utf-8") == before


def test_reissue_accepts_repo_root_path_form(tmp_path):
    # La forme racine-du-depot (celle que la garde imprime dans le remede) doit
    # etre resolue comme la forme portable.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "copy.ipynb", {"coursia": {"id": "nb-2222222222"}})
    count, _ = notebook_ids.mint(tmp_path, reissue="MyIA.AI.Notebooks/S/copy.ipynb", apply=True)
    assert count == 1
    assert notebook_ids.read_id(base / "copy.ipynb") != "nb-2222222222"


# --- controle ---

def test_check_clean(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-1111111111"}})
    _mk_nb(base, "B.ipynb", {"coursia": {"id": "nb-2222222222"}})
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 0, failures
    assert failures == []


def test_check_duplicate_id(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-1111111111"}})
    _mk_nb(base, "B.ipynb", {"coursia": {"id": "nb-1111111111"}})
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 1
    assert any("porte par 2 carnets" in f for f in failures)


def test_check_bad_format(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-TOOLONG"}})
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 1
    assert any("hors format" in f for f in failures)


def test_check_conservation_missing_id(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "B.ipynb", {"kernelspec": {"name": "python3"}})  # pas d'id
    ledger = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
    ledger.parent.mkdir(parents=True)
    ledger.write_text(
        "ancien\tnouveau\tdate\tlane\nS/A.ipynb\tS/B.ipynb\t2026-12-01\tlane\n",
        encoding="utf-8")
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 1
    assert any("conservation" in f for f in failures)


def test_check_conservation_id_preserved(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "B.ipynb", {"coursia": {"id": "nb-5555555555"}})  # id present
    ledger = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
    ledger.parent.mkdir(parents=True)
    ledger.write_text(
        "ancien\tnouveau\tdate\tlane\nS/A.ipynb\tS/B.ipynb\t2026-12-01\tlane\n",
        encoding="utf-8")
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 0, failures


def test_check_conservation_ignores_non_notebook_targets(tmp_path):
    # Le registre consigne aussi les deplacements de fichiers compagnons
    # (.py, .png, .md) : ils ne portent pas d'identifiant et ne doivent pas
    # produire de constat de conservation.
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "B.ipynb", {"coursia": {"id": "nb-6666666666"}})
    for name in ("diag.py", "fig.png", "notes.md"):
        (base / name).write_text("x", encoding="utf-8")
    ledger = tmp_path / "docs" / "reference" / "rename-ledger.tsv"
    ledger.parent.mkdir(parents=True)
    ledger.write_text(
        "ancien\tnouveau\tdate\tlane\n"
        "S/A.ipynb\tS/B.ipynb\t2026-12-01\tlane\n"
        "S/old_diag.py\tS/diag.py\t2026-12-01\tlane\n"
        "S/old_fig.png\tS/fig.png\t2026-12-01\tlane\n"
        "S/old_notes.md\tS/notes.md\t2026-12-01\tlane\n",
        encoding="utf-8")
    code, failures, notes = notebook_ids.check(tmp_path)
    assert code == 0, failures


# --- resolution ---

def test_resolve_id_to_path_and_back(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-3333333333"}})
    path, _ = notebook_ids.resolve("nb-3333333333", tmp_path)
    assert path == "S/A.ipynb"
    ident, _ = notebook_ids.resolve("S/A.ipynb", tmp_path)
    assert ident == "nb-3333333333"


def test_resolve_ambiguous_and_missing(tmp_path):
    base = tmp_path / "MyIA.AI.Notebooks" / "S"
    _mk_nb(base, "A.ipynb", {"coursia": {"id": "nb-4444444444"}})
    _mk_nb(base, "B.ipynb", {"coursia": {"id": "nb-4444444444"}})
    path, msgs = notebook_ids.resolve("nb-4444444444", tmp_path)
    assert path is None
    assert any("ambigu" in m for m in msgs)
    path, _ = notebook_ids.resolve("nb-9999999999", tmp_path)
    assert path is None
