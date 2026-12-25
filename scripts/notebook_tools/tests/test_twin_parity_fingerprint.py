"""Empreinte structurelle et refus du re-stamp aveugle (#22267).

Le registre de parite atteste « lu a parite le <date> par <lane> », mais
l'attestation ne disait pas CE QUI a bouge : `--update` ecrivait les SHAs
courants sans rien dire du cote qui avait bouge. Une variation asymetrique
(un seul cote modifie) est precisement la forme d'une rupture de parite ;
la laisser passer par un re-stamp automatique datait une attestation
n'affirmant rien.

Ce module eprouve :

- l'empreinte structurelle (cellules, sections, exercices, corrections,
  assertions, sorties) et son delta ;
- l'equivalence de deux deltas (deux cotes ont-ils bouge ensemble ?) ;
- la classification `ok` / `non-structurel` / `indetermine` / `symetrique` /
  `divergent` / `asymetrique` ;
- le refus de `--update` sur une variation asymetrique (rien n'est ecrit) --
  y compris quand le delta structurel du cote qui bouge est NUL : l'empreinte
  ne voit ni la valeur d'une sortie ni le texte d'une cellule ;
- l'ecriture d'une attestation `audit_kind: measured` avec une raison
  MESUREE sur une variation symetrique ou non structurelle ;
- l'echappement explicite `--reason ... --audit-kind manual` ;
- le mode `--fingerprint` (read-only) qui rend la classification.
"""
from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest
import yaml

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))

import check_twin_parity as ctp  # noqa: E402
from jumeaux import twin_parity_fingerprint as tpf  # noqa: E402


# --- fixtures ----------------------------------------------------------------


def _nb(cells: list[dict]) -> str:
    return json.dumps({"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5})


def _md(text: str) -> dict:
    return {"cell_type": "markdown", "metadata": {}, "source": [text]}


def _code(text: str) -> dict:
    return {"cell_type": "code", "metadata": {}, "execution_count": 1,
            "outputs": [], "source": [text]}


def _git(repo: Path, *args: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        ["git", "-c", "user.name=test", "-c", "user.email=test@example.com", *args],
        capture_output=True, text=True, encoding="utf-8", errors="replace",
        cwd=str(repo), check=True,
    )


def _make_repo(tmp_path: Path, files: dict[str, str]) -> Path:
    repo = tmp_path / "mini_repo"
    repo.mkdir()
    _git(repo, "init", "-q")
    for rel, content in files.items():
        f = repo / rel
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(content, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", "fixture")
    return repo


def _write(repo: Path, rel: str, content: str, msg: str = "change") -> None:
    (repo / rel).write_text(content, encoding="utf-8")
    _git(repo, "add", "-A")
    _git(repo, "commit", "-q", "-m", msg)


def _registry(tmp_path: Path, name: str, py: str, cs: str | None = None,
              rust: str | None = None) -> Path:
    reg = tmp_path / "registry"
    (reg / ctp._slug(name)).mkdir(parents=True, exist_ok=True)
    entry = {"name": name, "family": "Fixture", "python": py,
             "parity_level": "surface"}
    if cs:
        entry["csharp"] = cs
    if rust:
        entry["rust"] = rust
    (reg / f"{ctp._slug(name)}.yaml").write_text(
        yaml.safe_dump(entry, allow_unicode=True, sort_keys=False), encoding="utf-8")
    return reg


def _run(repo: Path, reg: Path, *extra: str) -> subprocess.CompletedProcess:
    cmd = [sys.executable, str(Path(ctp.__file__).resolve()),
           "--registry", str(reg), "--repo-root", str(repo), *extra]
    return subprocess.run(cmd, capture_output=True, text=True,
                          encoding="utf-8", errors="replace")


def _attestations(reg: Path, name: str) -> list[dict]:
    d = reg / ctp._slug(name)
    out = []
    for f in sorted(d.glob("*.yaml")):
        data = yaml.safe_load(f.read_text(encoding="utf-8"))
        if isinstance(data, dict):
            out.append(data)
    return out


# --- empreinte unitaire ------------------------------------------------------


def test_fingerprint_compte_la_structure():
    nb = {
        "cells": [
            _md("# Titre\n\n## Section A"),
            _code("assert 1 == 1"),
            _md("## Exercice 1\n\nA completer"),
            _code("# TODO etudiant\nprint('a completer')"),
            _md("### Solution\n\nLa reponse"),
        ],
        "metadata": {},
    }
    fp = tpf.fingerprint(nb)
    assert fp["cells"] == 5
    assert fp["code_cells"] == 2
    assert fp["markdown_cells"] == 3
    assert fp["exercises"] == 1  # une seule cellule mentionne un exercice
    assert fp["stubs"] == 2
    assert fp["solutions"] == 1
    assert fp["asserts"] == 1
    assert fp["headings"] == ["titre", "section a", "exercice 1", "solution"]


def test_fingerprint_ignore_le_titre_mais_pas_le_nombre_de_sections():
    a = tpf.fingerprint({"cells": [_md("## Interpretation")], "metadata": {}})
    b = tpf.fingerprint({"cells": [_md("## Interprétation")], "metadata": {}})
    assert a["headings"] == b["headings"]  # accent et casse neutralises


def test_stub_et_solution_comptes_quelle_que_soit_la_typographie():
    # Un stub ne doit pas echapper au compte selon que le carnet ecrit
    # « a completer » (C.1), « à compléter », ou une forme mixte.
    for forme in ("A completer", "à compléter", "a compléter", "à completer"):
        fp = tpf.fingerprint({"cells": [_md("## Exercice\n\n" + forme)], "metadata": {}})
        assert fp["stubs"] == 1, forme
    for forme in ("Exemple resolu", "Exemple résolu"):
        fp = tpf.fingerprint({"cells": [_md("### " + forme)], "metadata": {}})
        assert fp["solutions"] == 1, forme


def test_delta_measure_les_compteurs_et_les_sections():
    avant = tpf.fingerprint({"cells": [_md("## A")], "metadata": {}})
    apres = tpf.fingerprint({"cells": [_md("## A"), _md("## B"), _code("x = 1")], "metadata": {}})
    d = tpf.delta(avant, apres)
    assert d["cells"] == 2
    assert d["markdown_cells"] == 1
    assert d["code_cells"] == 1
    assert d["headings_added"] == ["b"]
    assert d["headings_removed"] == []


def test_equivalent_ignore_les_titres_mais_pas_les_compteurs():
    d1 = {"cells": 1, "code_cells": 1, "markdown_cells": 0, "exercises": 0,
          "stubs": 0, "solutions": 0, "asserts": 0, "code_with_outputs": 0,
          "headings_added": ["a"], "headings_removed": []}
    d2 = dict(d1, headings_added=["b"])
    assert tpf.equivalent(d1, d2)  # meme nombre de sections, titres differents
    assert not tpf.equivalent(d1, dict(d1, cells=2))
    assert not tpf.equivalent(d1, dict(d1, headings_added=["a", "c"]))


def test_side_status_cinq_etats():
    d = tpf.delta(tpf.fingerprint({"cells": [_md("## A")], "metadata": {}}),
                  tpf.fingerprint({"cells": [_md("## A"), _md("## B")], "metadata": {}}))
    assert tpf.side_status(False, d) == "inchange"
    assert tpf.side_status(True, d) == "structurel"
    # le contenu a bouge, aucun compteur ne bouge : sorties re-executees, prose
    # reecrite -- ce n'est PAS une rupture de parite en soi
    assert tpf.side_status(True, tpf.delta({}, {})) == "non-structurel"
    # l'etat d'AVANT est illisible, mais le MOUVEMENT est mesure : la
    # comparaison structurelle est impossible, pas le constat
    assert tpf.side_status(True, None) == "non-comparable"
    # aucune mesure possible du cote courant : le mouvement lui-meme est inconnu
    assert tpf.side_status(None, None) == "inconnu"


def test_classification_sept_cas():
    d = {"cells": 1, "code_cells": 1, "markdown_cells": 0, "exercises": 0,
         "stubs": 0, "solutions": 0, "asserts": 0, "code_with_outputs": 0,
         "headings_added": [], "headings_removed": []}
    nul = {k: 0 for k in tpf.COUNTERS}
    nul.update({"headings_added": [], "headings_removed": []})
    # rien n'a bouge
    assert tpf.classify((False, None), (False, None)) == "ok"
    # un seul cote a bouge : la forme d'une rupture de parite
    assert tpf.classify((True, d), (False, None)) == "asymetrique"
    # les deux cotes ont bouge de facon equivalente : parite plausible
    assert tpf.classify((True, d), (True, dict(d))) == "symetrique"
    # les deux ont bouge differemment : deux editions, pas une parite
    assert tpf.classify((True, d), (True, dict(d, cells=2))) == "divergent"
    # les deux ont bouge sans changement de structure
    assert tpf.classify((True, nul), (True, dict(nul))) == "non-structurel"
    # le MOUVEMENT d'un cote est inconnu : on ne presume rien, on refuse
    assert tpf.classify((None, None), (False, None)) == "indetermine"
    # le mouvement des deux cotes est mesure, la comparaison ne l'est pas :
    # l'asymetrie est ecartee par le mouvement lui-meme
    assert tpf.classify((True, None), (True, d)) == "non-comparable"


def test_asymetrie_se_lit_sur_le_mouvement_seul():
    """Regression #22267 : l'asymetrie ne depend d'aucun delta.

    L'empreinte d'AVANT peut etre illisible (blob absent de l'historique,
    clone partiel) : le MOUVEMENT, lui, se mesure toujours (empreinte de
    contenu enregistree contre empreinte a HEAD). Un cote qui a bouge sans
    que l'autre suive reste donc detectable -- c'est la classe que #22267
    veut voir passer en premier.
    """
    d = {"cells": 1, "code_cells": 1, "markdown_cells": 0, "exercises": 0,
         "stubs": 0, "solutions": 0, "asserts": 0, "code_with_outputs": 0,
         "headings_added": [], "headings_removed": []}
    # python a bouge (delta illisible), csharp n'a pas bouge
    assert tpf.classify((True, None), (False, None)) == "asymetrique"
    # et l'inverse, symetrique
    assert tpf.classify((False, None), (True, None)) == "asymetrique"


def test_variation_dun_seul_cote_reste_asymetrique_meme_sans_delta():
    """Regression : un delta NUL n'acquitte pas la parite.

    L'empreinte compte cellules, sections, exercices, corrections et
    assertions ; elle ne voit ni la valeur d'une sortie re-executee ni le
    texte d'une cellule de prose. Un cote seul dont la prose change est donc
    asymetrique avec un delta nul -- et c'est bien une divergence quand
    l'autre cote dit autre chose (mesure : `Complexity-03d`, une cellule
    markdown d'un seul cote, deux formulations differentes, commentaire
    7259581133 de #22267).
    """
    nul = {k: 0 for k in tpf.COUNTERS}
    nul.update({"headings_added": [], "headings_removed": []})
    assert tpf.classify((True, nul), (False, None)) == "asymetrique"
    assert tpf.classify((True, nul), (True, dict(nul))) == "non-structurel"


def test_describe_dit_ce_qui_a_bouge():
    d = {"cells": 2, "code_cells": 1, "markdown_cells": 1, "exercises": 0,
         "stubs": 0, "solutions": 0, "asserts": 3, "code_with_outputs": 0,
         "headings_added": ["x"], "headings_removed": []}
    txt = tpf.describe("symetrique", [
        {"side": "python", "changed": True, "delta": d},
        {"side": "csharp", "changed": True, "delta": dict(d)},
    ])
    assert "python" in txt and "csharp" in txt
    assert "cells +2" in txt
    assert "asserts +3" in txt
    # la raison declare ce qu'elle n'etablit pas
    assert tpf.LIMITE_DECLAREE in txt


def test_describe_nomme_le_cote_qui_bouge_seul():
    d = {k: 0 for k in tpf.COUNTERS}
    d.update({"headings_added": [], "headings_removed": []})
    txt = tpf.describe("asymetrique", [
        {"side": "python", "changed": True, "delta": d},
        {"side": "csharp", "changed": False, "delta": None},
    ])
    assert "python" in txt and "csharp" in txt
    assert "sans que" in txt


# --- end-to-end : le refus du re-stamp aveugle --------------------------------

_PY_CELLS = [_md("# Titre\n\n## Introduction"), _code("assert 1 == 1")]
_CS_CELLS = [_md("# Titre\n\n## Introduction"), _code("Assert.True(true);")]
_AUDIT_FLAGS = ("--no-open-claims-floor", "--no-allocate-against")


def _first_audit(repo: Path, reg: Path, name: str = "P-10") -> None:
    _run(repo, reg, "--update", "--pair", name, "--by", "myia-po-2023:CoursIA",
         *_AUDIT_FLAGS)


def test_update_ecrit_une_premiere_attestation_sans_raison(tmp_path):
    """Une paire jamais auditee n'est pas un re-stamp : elle s'atteste."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    audits = _attestations(reg, "P-10")
    assert len(audits) == 1, audits
    # premiere attestation : rien a comparer, donc aucune raison mesuree
    assert not audits[0].get("reason")


def test_update_refuse_une_variation_asymetrique(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    # puis UN seul cote bouge : forme exacte d'une rupture de parite
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode != 0, r.stdout + r.stderr
    assert "ASYMETRIQUE" in (r.stdout + r.stderr)
    # rien n'est ecrit : l'attestation refusee laisse la preuve precedente
    assert len(_attestations(reg, "P-10")) == 1


def test_update_refuse_une_variation_asymetrique_sans_delta_structurel(tmp_path):
    """Un cote seul dont la PROSE change reste asymetrique (delta nul).

    Regression mesuree sur `Complexity-03d` (commentaire 7259581133 de
    #22267) : une cellule markdown d'un seul cote, deux formulations
    differentes. L'empreinte structurelle ne voit pas le texte de la
    cellule : la variation doit donc etre refusee, pas stampée.
    """
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    # une cellule de prose change, sans nouvelle section ni nouvelle cellule
    _write(repo, "nb/py-10.ipynb", _nb([_md("# Titre\n\n## Introduction"),
                                        _md("Une formulation."),
                                        _code("assert 1 == 1")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode != 0, r.stdout + r.stderr
    assert "ASYMETRIQUE" in (r.stdout + r.stderr)
    assert len(_attestations(reg, "P-10")) == 1


def test_update_ecrit_une_attestation_mesuree_sur_variation_symetrique(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    # les deux cotes bougent de la meme facon : +1 section, +1 cellule de code
    new_py = _nb(_PY_CELLS + [_md("## Resultats"), _code("valeur = 2")])
    new_cs = _nb(_CS_CELLS + [_md("## Resultats"), _code("var valeur = 2;")])
    _write(repo, "nb/py-10.ipynb", new_py)
    _write(repo, "nb/cs-10.ipynb", new_cs)
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    audits = _attestations(reg, "P-10")
    assert len(audits) == 2, audits
    last = audits[-1]
    assert last.get("audit_kind") == "measured"
    assert str(last.get("reason") or "").strip(), last
    assert "symetrique" in last["reason"]


def test_update_ecrit_une_attestation_mesuree_sur_variation_non_structurelle(tmp_path):
    """Les deux cotes ont bouge sans changement de structure : la parite
    structurelle est conservee, la raison mesuree le dit."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    # la prose d'une cellule change des deux cotes : ni cellule ni section
    # ajoutee -- le contenu bouge, la structure non
    _write(repo, "nb/py-10.ipynb", _nb([_md("# Titre\n\n## Introduction\n\nProse python."),
                                        _code("assert 1 == 1")]))
    _write(repo, "nb/cs-10.ipynb", _nb([_md("# Titre\n\n## Introduction\n\nProse csharp."),
                                        _code("Assert.True(true);")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    last = _attestations(reg, "P-10")[-1]
    assert last.get("audit_kind") == "measured"
    assert "non-structurel" in last["reason"]


def test_update_refuse_une_variation_divergente(tmp_path):
    """Deux editions distinctes : la parite ne se presume pas."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## A"), _md("## B")]))
    _write(repo, "nb/cs-10.ipynb", _nb(_CS_CELLS + [_md("## A")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode != 0, r.stdout + r.stderr
    assert "DIVERGENT" in (r.stdout + r.stderr)
    assert len(_attestations(reg, "P-10")) == 1


def test_update_accepte_une_raison_manuelle_sur_variation_divergente(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## A"), _md("## B")]))
    _write(repo, "nb/cs-10.ipynb", _nb(_CS_CELLS + [_md("## A")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             "--reason", "Les deux cotes ont ete relus : ecart documente.",
             "--audit-kind", "manual", *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    last = _attestations(reg, "P-10")[-1]
    assert last.get("audit_kind") == "manual"
    assert "relus" in last["reason"]


def test_update_accepte_une_raison_manuelle_sur_variation_asymetrique(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             "--reason", "Section ajoutee cote Python, relue cote C# : parite conservee.",
             "--audit-kind", "manual", *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    last = _attestations(reg, "P-10")[-1]
    assert last.get("audit_kind") == "manual"
    assert "relue" in last["reason"]


def _audit_files(reg: Path, name: str) -> list[Path]:
    return sorted((reg / ctp._slug(name)).glob("*.yaml"))


def _sans_reference(reg: Path, name: str) -> None:
    """Efface la reference enregistree du cote python.

    Le MOUVEMENT de ce cote devient impossible a mesurer : on ignore s'il a
    bouge depuis le dernier audit, donc l'asymetrie peut se cacher derriere.
    """
    for f in _audit_files(reg, name):
        data = yaml.safe_load(f.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            continue
        data.pop("python_sha", None)
        data.pop("content_python_sha", None)
        f.write_text(yaml.safe_dump(data, allow_unicode=True, sort_keys=False),
                     encoding="utf-8")


def _blob_avant_illisible(reg: Path, name: str) -> None:
    """Rend l'empreinte d'AVANT du cote python illisible, le MOUVEMENT mesurable.

    `content_python_sha` (l'empreinte de CONTENU) reste la vraie : le
    mouvement est donc mesure correctement. C'est le blob d'AVANT qui ne peut
    plus etre relu -> la COMPARAISON structurelle est impossible, le
    mouvement ne l'est pas.
    """
    for f in _audit_files(reg, name):
        data = yaml.safe_load(f.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            continue
        data["python_sha"] = "0" * 40
        f.write_text(yaml.safe_dump(data, allow_unicode=True, sort_keys=False),
                     encoding="utf-8")


def test_update_refuse_quand_le_mouvement_est_impossible(tmp_path):
    """Mouvement non mesure : l'asymetrie peut se cacher derriere -> refus.

    Le cote python n'a plus de reference enregistree : on ignore s'il a bouge
    depuis le dernier audit. L'organe refuse d'ecrire et laisse la preuve
    precedente en place.
    """
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _sans_reference(reg, "P-10")
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode != 0, r.stdout + r.stderr
    assert "INDETERMINE" in (r.stdout + r.stderr)
    assert len(_attestations(reg, "P-10")) == 1


def test_update_ecrit_quand_seule_la_comparaison_est_impossible(tmp_path):
    """Mouvement mesure des deux cotes, COMPARAISON impossible -> ecriture honnete.

    Les deux cotes ont bouge (l'asymetrie est ecartee par le mouvement
    lui-meme), mais l'empreinte d'AVANT du cote python ne peut pas etre relue :
    l'organe ecrit l'attestation avec `audit_kind: indeterminate` et une
    raison qui dit que la comparaison n'a pas eu lieu.
    """
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _blob_avant_illisible(reg, "P-10")
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Resultats")]))
    _write(repo, "nb/cs-10.ipynb", _nb(_CS_CELLS + [_md("## Resultats")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    audits = _attestations(reg, "P-10")
    assert len(audits) == 2, audits
    last = audits[-1]
    assert last.get("audit_kind") == "indeterminate", last
    assert "non-comparable" in last["reason"], last


def test_update_accepte_une_raison_nommee_sur_variation_indeterminate(tmp_path):
    """Le genre `indeterminate` nomme par l'agent prime sur la raison mesuree."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _blob_avant_illisible(reg, "P-10")
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--update", "--pair", "P-10", "--by", "myia-po-2023:CoursIA",
             "--reason", "Empreinte d'avant introuvable : les deux cotes ont ete relus.",
             "--audit-kind", "indeterminate", *_AUDIT_FLAGS)
    assert r.returncode == 0, r.stdout + r.stderr
    last = _attestations(reg, "P-10")[-1]
    assert last.get("audit_kind") == "indeterminate"
    assert "relus" in last["reason"]


def test_update_refuse_une_variation_asymetrique_du_cote_rust(tmp_path):
    """Un triplet (python + csharp + rust) est mesure sur SES trois cotes."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS),
                                 "nb/rs-10.ipynb": _nb(_PY_CELLS)})
    reg = _registry(tmp_path, "T-10", "nb/py-10.ipynb", "nb/cs-10.ipynb",
                    "nb/rs-10.ipynb")
    _first_audit(repo, reg, "T-10")
    _write(repo, "nb/rs-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--update", "--pair", "T-10", "--by", "myia-po-2023:CoursIA",
             *_AUDIT_FLAGS)
    assert r.returncode != 0, r.stdout + r.stderr
    assert "ASYMETRIQUE" in (r.stdout + r.stderr)
    assert len(_attestations(reg, "T-10")) == 1


def test_mode_fingerprint_classe_la_variation(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--fingerprint", "--pair", "P-10", "--json")
    assert r.returncode == 0, r.stdout + r.stderr
    data = json.loads(r.stdout)
    assert data["pairs"][0]["classification"] == "asymetrique"
    assert data["asymmetric"] == 1
    # le statut de chaque cote est expose
    statuts = {s["side"]: s["status"] for s in data["pairs"][0]["sides"]}
    assert statuts == {"python": "structurel", "csharp": "inchange"}
    # le mode est read-only : aucune attestation ecrite
    assert len(_attestations(reg, "P-10")) == 1


def test_mode_fingerprint_check_sort_en_1_si_asymetrique(tmp_path):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--fingerprint", "--check", "--pair", "P-10")
    assert r.returncode == 1, r.stdout + r.stderr


def test_mode_fingerprint_check_ne_sort_pas_en_1_si_indetermine(tmp_path):
    """`indetermine` est une MESURE IMPOSSIBLE, pas un constat : il ne fait
    pas rougir le controle (seules les formes de rupture le font)."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _sans_reference(reg, "P-10")
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Nouveau")]))
    r = _run(repo, reg, "--fingerprint", "--check", "--pair", "P-10")
    assert r.returncode == 0, r.stdout + r.stderr


def test_mode_fingerprint_check_ne_sort_pas_en_1_si_non_comparable(tmp_path):
    """`non-comparable` est une COMPARAISON impossible, pas un constat : les
    deux cotes ont bouge, donc l'asymetrie est ecartee par le mouvement."""
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    _first_audit(repo, reg)
    _blob_avant_illisible(reg, "P-10")
    _write(repo, "nb/py-10.ipynb", _nb(_PY_CELLS + [_md("## Resultats")]))
    _write(repo, "nb/cs-10.ipynb", _nb(_CS_CELLS + [_md("## Resultats")]))
    r = _run(repo, reg, "--fingerprint", "--check", "--pair", "P-10")
    assert r.returncode == 0, r.stdout + r.stderr


@pytest.mark.parametrize("mode", ["--fingerprint"])
def test_mode_fingerprint_ne_touche_rien(tmp_path, mode):
    repo = _make_repo(tmp_path, {"nb/py-10.ipynb": _nb(_PY_CELLS),
                                 "nb/cs-10.ipynb": _nb(_CS_CELLS)})
    reg = _registry(tmp_path, "P-10", "nb/py-10.ipynb", "nb/cs-10.ipynb")
    before = sorted(p.name for p in reg.rglob("*"))
    _run(repo, reg, mode, "--pair", "P-10")
    assert sorted(p.name for p in reg.rglob("*")) == before
