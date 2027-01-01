"""Tests de l'organe de confrontation des copies C# de MT19937.

Les tests de jugement et d'inventaire sont en Python pur. Ceux qui compilent
les copies demandent dotnet et numpy ; ils sont sautes si l'un manque.
"""
from __future__ import annotations

import importlib.util
import json
import re
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import mt19937_confrontation as organ  # noqa: E402

REPO = Path(__file__).resolve().parents[3]

mesurable = pytest.mark.skipif(
    shutil.which("dotnet") is None or importlib.util.find_spec("numpy") is None,
    reason="dotnet ou numpy absent : cote C# non mesurable",
)


def copie(nom: str) -> organ.Copie:
    return next(c for c in organ.COPIES if c.nom == nom)


# ------------------------------------------------------------------ inventaire
def test_inventaire_du_depot_egal_aux_copies_declarees():
    assert organ.inventaire(REPO) == {c.carnet for c in organ.COPIES}


def test_inventaire_voit_une_copie_non_declaree(tmp_path):
    dossier = tmp_path / "MyIA.AI.Notebooks"
    dossier.mkdir()
    nb = {"metadata": {"kernelspec": {"name": ".net-csharp"}},
          "cells": [{"cell_type": "code", "source": ["var a = 1812433253u;"]}]}
    (dossier / "Neuf-CSharp.ipynb").write_text(json.dumps(nb), encoding="utf-8")
    (dossier / "Organe.cs").write_text("const uint A = 0x9908_b0dfu;", encoding="utf-8")
    assert organ.inventaire(tmp_path) == {
        "MyIA.AI.Notebooks/Neuf-CSharp.ipynb", "MyIA.AI.Notebooks/Organe.cs"}


def test_chaque_methode_publique_extraite_est_appelee():
    """Aucun derive expose par une copie n'echappe a la confrontation."""
    declaration = re.compile(
        r"^[ \t]*public\s+(?:static\s+)?[\w<>\[\](), ]+?\s+(\w+)\s*(?:<\w+>)?\(", re.M)
    for c in organ.COPIES:
        if not c.types:
            continue
        code = organ.extraire(REPO, c)
        appels = " ".join(op.cs for op in organ.ops_de(c, REPO)) + f" {c.mot}("
        if c.nom == "DecPyMC06":
            appels += " Seed("        # amorcage, appele par le harnais
        noms = set(declaration.findall(code)) - set(c.types)
        oublies = sorted(n for n in noms if not re.search(rf"\b{n}\s*\(", appels))
        assert not oublies, f"{c.nom} : methodes non confrontees {oublies}"


def test_exclusion_normal_permutation_tient_pour_la_lignee_cpython():
    for c in organ.COPIES:
        if c.lignee == "cpython":
            code = organ.extraire(REPO, c)
            absentes = ("Normal", "Permutation", "Gauss")
            if c.nom != "Geometry03b":
                absentes += ("Uniform",)
            motif = r"\b(?:" + "|".join(absentes) + r")\s*\("
            assert not re.search(motif, code), c.nom


# -------------------------------------------------------------------- jugement
def paires(ecarts: dict) -> tuple[dict, dict]:
    """Sorties C# et reference fabriquees pour l'ecart Sample2."""
    ref = {s: [0] * (20 * len(organ.TAILLES_PAIRES)) for s in organ.GRAINES}
    cs = {s: list(v) for s, v in ref.items()}
    for (seed, n), (rang, paire_cs, paire_ref) in ecarts.items():
        a = 20 * organ.TAILLES_PAIRES.index(n) + 2 * (rang - 1)
        cs[seed][a:a + 2], ref[seed][a:a + 2] = paire_cs, paire_ref
    return cs, ref


CLE = "ICT03/sample2_hors_pool"


def test_ecart_connu_reste_nomme():
    cs, ref = paires(organ.ECARTS_CONNUS[CLE][1])
    assert organ.juger(CLE, cs, ref, True)[0] == "ECART CONNU"


@pytest.mark.parametrize("ecarts", [
    {},                                                   # ecart disparu
    {(3, 22): (10, (17, 21), (17, 15))},                  # ecart reduit
    {(3, 22): (9, (17, 21), (17, 15)), (11, 22): (2, (14, 21), (14, 16))},
])
def test_ecart_connu_modifie_fait_echouer(ecarts):
    verdict = organ.juger(CLE, *paires(ecarts), True)[0]
    assert verdict == "ECART CONNU MODIFIE"
    bilan = {"resultats": [(copie("ICT03"), "sample2_hors_pool", 6, 0, verdict, "")],
             "numpy": [], "non_declares": [], "absents": []}
    assert organ.code_retour(bilan) == 1


def test_divergence_non_declaree():
    assert organ.juger("ICT03/shuffle", {0: [1, 2]}, {0: [2, 1]}, True)[0] == "ECART"
    assert organ.juger("ICT03/shuffle", {0: [1]}, {0: [1, 2]}, True)[0] == "ECART"
    assert organ.juger("x/y", {0: [1.0]}, {0: [1.0 + 1e-9]}, False)[0] == "ECART"


# ------------------------------------------------------- confrontation reelle
@pytest.fixture(scope="module")
def bilan():
    return organ.confronter(REPO)


def verdicts(bilan: dict) -> dict[str, str]:
    return {f"{r[0].nom}/{r[1]}": r[4] for r in bilan["resultats"]}


@mesurable
def test_depot_conforme_ou_ecarts_declares(bilan):
    v = verdicts(bilan)
    assert {k for k, x in v.items() if x != "CONFORME"} == set(organ.ECARTS_CONNUS)
    assert {v[k] for k in organ.ECARTS_CONNUS} == {"ECART CONNU"}
    assert organ.code_retour(bilan) == 0


@mesurable
def test_ict35_confronte_les_deux_modes(bilan):
    v = verdicts(bilan)
    for op in ("mots", "randbelow", "shuffle", "numpy_mots", "numpy_shuffle"):
        assert v[f"ICT35/{op}"] == "CONFORME"


@mesurable
def test_les_cinq_operations_numpy_sont_confrontees(bilan):
    v = verdicts(bilan)
    for op in ("random_sample", "normal", "uniform", "permutation", "shuffle"):
        assert v[f"Causalite06/{op}"] == "CONFORME"
    assert all(differe for *_, differe in bilan["numpy"])


def confronter_mutee(monkeypatch, nom: str, avant: str, apres: str) -> dict[str, str]:
    """Confronte une seule copie apres mutation de son code extrait."""
    extraire = organ.extraire

    def muter(repo, c):
        code = extraire(repo, c)
        assert avant in code
        return code.replace(avant, apres)

    monkeypatch.setattr(organ, "extraire", muter)
    monkeypatch.setattr(organ, "COPIES", (copie(nom),))
    return verdicts(organ.confronter(REPO))


@mesurable
def test_shuffle_altere_est_vu(monkeypatch):
    v = confronter_mutee(monkeypatch, "ICT03b", "i >= 1; i--", "i >= 2; i--")
    assert v["ICT03b/shuffle"] == "ECART"
    assert v["ICT03b/sample"] == "CONFORME"


@mesurable
def test_sample2_corrige_change_l_ecart_connu(monkeypatch):
    """Si le carnet est corrige, la declaration doit etre retiree."""
    v = confronter_mutee(
        monkeypatch, "ICT03", "public (int, int) Sample2(int n)\n    {",
        "public (int, int) Sample2(int n)\n    {\n"
        "        if (n > 21) { int x = _mt.RandBelow(n), y = _mt.RandBelow(n);\n"
        "            while (y == x) y = _mt.RandBelow(n); return (x, y); }")
    assert v["ICT03/sample2_hors_pool"] == "ECART CONNU MODIFIE"
    assert v["ICT03/sample2"] == "CONFORME"
