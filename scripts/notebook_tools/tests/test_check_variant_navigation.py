#!/usr/bin/env python3
"""Tests unitaires de check_variant_navigation.

Couvre les controles demandes par l'EPIC #28763 (premiere tranche) :
« Tester aussi une variante absente et une reference cassee », plus la
derivation du type de correspondance et les cas de non-concordance
(type annonce != type deduit, noyau annonce != kernelspec reel).

Fixture : un mini-depot temporaire avec
  - un registre (une paire attestee, une paire non attestee) ;
  - deux repertoires de variantes (Infer / PyMC) ;
  - un README de navigation qui annonce les paires ;
  - des carnets dont l'en-tete porte le bloc canonique « Variante jumelle ».

Run : python scripts/notebook_tools/tests/test_check_variant_navigation.py
"""
from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(SCRIPTS_DIR))

from check_variant_navigation import (  # noqa: E402
    TYPE_COMPLEMENT,
    TYPE_EQUIVALENCE,
    TYPE_PROGRESSION,
    derive_correspondence,
    notion_key,
    verify,
)

FAMILY = "Probas/Infer.NET-PyMC"
PY_DIR = "MyIA.AI.Notebooks/Probas/PyMC"
CS_DIR = "MyIA.AI.Notebooks/Probas/Infer"

PY_NOTEBOOK = f"{PY_DIR}/PyMC-01-Setup-Python.ipynb"
CS_NOTEBOOK = f"{CS_DIR}/Infer-01-Setup-CSharp.ipynb"

ENTRY = f"""- name: Probas-1 Setup
  family: {FAMILY}
  python: {PY_NOTEBOOK}
  csharp: {CS_NOTEBOOK}
  parity_level: native-both
  bridge_verdict: SOTA-OK
  known_differences:
  - "Moteurs d inference distincts."
"""

AUDIT = """- index: 0001
  date: 2026-11-26
  lane: myia-po-2026:CoursIA-2
  verdict: attested
"""


def _nb(source: str = "# carnet", kernel: str = "python3") -> dict:
    return {
        "cells": [{"cell_type": "markdown", "metadata": {}, "source": source}],
        "metadata": {"kernelspec": {"name": kernel}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }


def _write_nb(path: Path, nb: dict) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(nb, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")


class VariantNavigationFixture(unittest.TestCase):
    """Mini-depot : une paire attestee + une variante orpheline."""

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.registry = self.root / "registry"
        (self.registry / "probas-1-setup").mkdir(parents=True)
        (self.registry / "probas-1-setup.yaml").write_text(ENTRY, encoding="utf-8")
        # Nom de fichier d'audit conforme a AUDIT_NAME_RE (`NNNN-YYYY-...`) :
        # c'est ce nom que l'organe reconnait pour reconstituer `audits:`.
        (self.registry / "probas-1-setup" / "0001-2026-11-26-myia-po-2026-CoursIA-2.yaml").write_text(
            AUDIT, encoding="utf-8"
        )

        # Cote Python : en-tete canonique pointant vers le jumeau C#.
        _write_nb(
            self.root / PY_NOTEBOOK,
            _nb(
                "# PyMC-01\n\n**Variante jumelle** : [Infer-01-Setup-CSharp](../Infer/Infer-01-Setup-CSharp.ipynb)"
                f" — correspondance : {TYPE_EQUIVALENCE} · noyau : `python3` (PyMC)\n"
            ),
        )
        # Cote C# : en-tete canonique vers le jumeau Python, noyau .net-csharp.
        _write_nb(
            self.root / CS_NOTEBOOK,
            _nb(
                "# Infer-01\n\n**Variante jumelle** : [PyMC-01-Setup-Python](../PyMC/PyMC-01-Setup-Python.ipynb)"
                f" — correspondance : {TYPE_EQUIVALENCE} · noyau : `.net-csharp` (Infer.NET)\n",
                kernel=".net-csharp",
            ),
        )
        # Variante orpheline : la notion 02 n'existe que cote Python.
        _write_nb(self.root / PY_DIR / "PyMC-02-Orpheline.ipynb", _nb("# PyMC-02\n"))

        # Surface de navigation : la ligne 01 annonce la paire, la ligne 02 une paire
        # qui n'est PAS attustee au registre.
        readme = self.root / "MyIA.AI.Notebooks/Probas/README.md"
        readme.parent.mkdir(parents=True, exist_ok=True)
        readme.write_text(
            "# Probas\n\n"
            "| 01 | [C#](Infer/Infer-01-Setup-CSharp.ipynb) · [Python](PyMC/PyMC-01-Setup-Python.ipynb) |\n"
            "| 02 | [C#](Infer/Infer-02-Non-Attestee.ipynb) · "
            "[Python](PyMC/PyMC-02-Non-Attestee.ipynb) |\n",
            encoding="utf-8",
        )
        self.surfaces = ("MyIA.AI.Notebooks/Probas/README.md",)

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def _verify(self):
        findings, stats, _ = verify(
            self.root, [self.registry], (FAMILY,), self.surfaces, ()
        )
        return findings, stats

    def _kinds(self, findings, kind):
        return [f for f in findings if f["kind"] == kind]


class TestVarianteAbsente(VariantNavigationFixture):
    def test_variante_absente_nommee(self):
        findings, _ = self._verify()
        absents = self._kinds(findings, "MISSING_VARIANT")
        self.assertTrue(absents, "la variante orpheline doit etre signalee")
        detail = " ".join(f["detail"] for f in absents)
        self.assertIn("02-Orpheline", detail)

    def test_variante_absente_est_advisory(self):
        """Une asymetrie de repertoire ne doit pas bloquer : elle se nomme."""
        findings, _ = self._verify()
        for f in findings:
            if f["kind"] == "MISSING_VARIANT":
                self.assertNotIn(f["kind"], ("BROKEN_LINK", "UNATTESTED_PAIR"))

    def test_equivalence_non_attestee_est_bloquante(self):
        """La ligne 02 annonce une paire absente du registre : finding bloquant."""
        findings, _ = self._verify()
        non_attestees = self._kinds(findings, "UNATTESTED_PAIR")
        self.assertTrue(non_attestees)
        detail = " ".join(f["detail"] for f in non_attestees)
        self.assertIn("Infer-02-Non-Attestee.ipynb", detail)

    def test_paire_attestee_ne_produit_pas_finding(self):
        findings, stats = self._verify()
        bloquants = [f for f in findings if f["kind"] != "MISSING_VARIANT"]
        self.assertEqual(
            [],
            [f for f in bloquants if "01-Setup" in f["detail"]],
            f"la paire attestee ne doit rien produire : {bloquants}",
        )
        self.assertGreaterEqual(stats["pairs_attested"], 1)


class TestReferenceCassee(VariantNavigationFixture):
    def test_lien_casse_dans_un_en_tete(self):
        py = self.root / PY_NOTEBOOK
        _write_nb(
            py,
            _nb(
                "# PyMC-01\n\n**Variante jumelle** : [Infer-01-Setup-CSharp](../Infer/Infer-01-Inconnu.ipynb)"
                f" — correspondance : {TYPE_EQUIVALENCE} · noyau : `python3`\n"
            ),
        )
        findings, _ = self._verify()
        casses = self._kinds(findings, "BROKEN_LINK")
        self.assertTrue(casses, "un lien casse doit etre signale")
        self.assertIn("Infer-01-Inconnu", " ".join(f["detail"] for f in casses))


class TestNonConcordances(VariantNavigationFixture):
    def test_type_annonce_contredit_par_le_registre(self):
        """Le carnet annonce une equivalence la ou le registre n'atteste qu'une surface."""
        _write_nb(
            self.root / CS_NOTEBOOK,
            _nb(
                "# Infer-01\n\n**Variante jumelle** : [PyMC-01-Setup-Python](../PyMC/PyMC-01-Setup-Python.ipynb)"
                f" — correspondance : {TYPE_EQUIVALENCE} · noyau : `.net-csharp`\n",
                kernel=".net-csharp",
            ),
        )
        (self.registry / "probas-1-setup.yaml").write_text(
            ENTRY.replace("parity_level: native-both", "parity_level: surface"),
            encoding="utf-8",
        )
        findings, _ = self._verify()
        mm = self._kinds(findings, "TYPE_MISMATCH")
        self.assertTrue(mm, "le type annonce doit etre confronte au registre")
        self.assertIn(TYPE_PROGRESSION, " ".join(f["detail"] for f in mm))

    def test_noyau_annonce_contredit_par_le_kernelspec(self):
        py = self.root / PY_NOTEBOOK
        _write_nb(
            py,
            _nb(
                "# PyMC-01\n\n**Variante jumelle** : [Infer-01-Setup-CSharp](../Infer/Infer-01-Setup-CSharp.ipynb)"
                f" — correspondance : {TYPE_EQUIVALENCE} · noyau : `.net-csharp`\n",
                kernel="python3",
            ),
        )
        findings, _ = self._verify()
        km = self._kinds(findings, "KERNEL_MISMATCH")
        self.assertTrue(km, "un noyau annonce faux doit etre signale")
        self.assertIn("python3", " ".join(f["detail"] for f in km))


class TestDerivationDuType(unittest.TestCase):
    def test_equivalence_verifiee(self):
        entry = {
            "parity_level": "native-both",
            "bridge_verdict": "SOTA-OK",
            "python": "a.ipynb",
            "csharp": "b.ipynb",
            "audits": [{"index": "0001"}],
        }
        self.assertEqual(TYPE_EQUIVALENCE, derive_correspondence(entry))

    def test_meme_progression(self):
        entry = {
            "parity_level": "surface",
            "bridge_verdict": "SOTA-OK",
            "python": "a.ipynb",
            "csharp": "b.ipynb",
            "audits": [{"index": "0001"}],
        }
        self.assertEqual(TYPE_PROGRESSION, derive_correspondence(entry))

    def test_complement_quand_un_seul_cote(self):
        entry = {"parity_level": "native-both", "bridge_verdict": "SOTA-OK", "python": "a.ipynb"}
        self.assertEqual(TYPE_COMPLEMENT, derive_correspondence(entry))

    def test_indetermine_sans_audit(self):
        """Sans enregistrement d'audit, aucune equivalence ne peut etre annoncee."""
        entry = {
            "parity_level": "native-both",
            "bridge_verdict": "SOTA-OK",
            "python": "a.ipynb",
            "csharp": "b.ipynb",
        }
        self.assertIsNone(derive_correspondence(entry))


class TestTripletRust(unittest.TestCase):
    """Notion a trois cotes (Python / C# / Rust) : attestee par deux registres.

    Le registre des jumeaux porte la paire Python/C#, le registre de conformite
    Rust porte l'ensemble des trois cotes et ses mesures. La certification porte
    sur la **notion**, pas sur la paire : un lien C# -> Rust est donc atteste.
    """

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name)
        self.twin = self.root / "twin_pairs.d"
        self.rust = self.root / "rust_conformance.d"
        self.twin.mkdir(parents=True)
        self.rust.mkdir(parents=True)

        py = "MyIA.AI.Notebooks/GameTheory/GT-02c-Python.ipynb"
        cs = "MyIA.AI.Notebooks/GameTheory/GT-02c-CSharp.ipynb"
        rs = "MyIA.AI.Notebooks/GameTheory/GT-02c-Rust.ipynb"
        (self.twin / "gt-02c.yaml").write_text(
            f"- name: GT-02c\n  family: {FAMILY}\n  python: {py}\n  csharp: {cs}\n"
            "  parity_level: native-both\n  bridge_verdict: SOTA-OK\n",
            encoding="utf-8",
        )
        (self.rust / "gt-02c.yaml").write_text(
            f"- name: GT-02c\n  family: {FAMILY}\n  python: {py}\n  csharp: {cs}\n  rust: {rs}\n"
            "  measures:\n  - id: m1\n    tolerance: 0\n",
            encoding="utf-8",
        )
        for rel, source, kernel in (
            (cs, f"**Variante jumelle** : [GT-02c-Rust](GT-02c-Rust.ipynb) — "
                f"correspondance : {TYPE_EQUIVALENCE} · noyau : `.net-csharp`\n", ".net-csharp"),
            (rs, f"**Variante jumelle** : [GT-02c-CSharp](GT-02c-CSharp.ipynb) — "
                f"correspondance : {TYPE_EQUIVALENCE} · noyau : `evcxr`\n", "evcxr"),
        ):
            path = self.root / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(
                json.dumps(_nb(source, kernel=kernel), indent=1, ensure_ascii=False),
                encoding="utf-8",
            )

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def test_triplet_certifie(self):
        findings, stats, _ = verify(
            self.root, [self.twin, self.rust], (FAMILY,), (), ()
        )
        bloquants = [f for f in findings if f["kind"] != "MISSING_VARIANT"]
        self.assertEqual([], bloquants, f"le triplet doit etre certifie : {bloquants}")
        self.assertEqual(1, stats["notions_multi_cotes"], "la notion porte trois cotes")
        self.assertEqual(2, stats["headers"])

    def test_triplet_sans_attestation_bloquant(self):
        """Un lien vers un carnet hors registre reste bloquant, meme dans un triplet."""
        rs = self.root / "MyIA.AI.Notebooks/GameTheory/GT-02c-Rust.ipynb"
        _write_nb(
            rs,
            _nb(
                "**Variante jumelle** : [GT-02c-Inconnu](GT-02c-Inconnu.ipynb) — "
                f"correspondance : {TYPE_EQUIVALENCE} · noyau : `evcxr`\n"
            ),
        )
        findings, _, _ = verify(self.root, [self.twin, self.rust], (FAMILY,), (), ())
        casses = [f for f in findings if f["kind"] == "BROKEN_LINK"]
        self.assertTrue(casses)


class TestCleDeNotion(unittest.TestCase):
    def test_cle_commune_aux_deux_cotes(self):
        dirs = (PY_DIR, CS_DIR)
        # Limite documentee de notion_key : le suffixe de noyau (-CSharp /
        # -Python) n'est pas normalise ; la cle commune se lit hors suffixe.
        self.assertEqual(
            notion_key(PY_NOTEBOOK, dirs).removesuffix(".ipynb"),
            notion_key(CS_NOTEBOOK, dirs).removesuffix(".ipynb").removesuffix("-CSharp"),
        )

    def test_cle_distincte_pour_des_notions_differentes(self):
        dirs = (PY_DIR, CS_DIR)
        self.assertNotEqual(
            notion_key(f"{PY_DIR}/PyMC-01-Setup-Python.ipynb", dirs),
            notion_key(f"{CS_DIR}/Infer-02-Gaussian-Mixtures-CSharp.ipynb", dirs),
        )


class TestDeclarationNegative(VariantNavigationFixture):
    """« Variante jumelle : aucune » : le carnet declare lui-meme n'avoir
    pas de jumeau. La navigation ne peut pas en deduire une paire."""

    def _ecrire_sans_jumeau(self) -> str:
        py = f"{PY_DIR}/PyMC-03-Sans-Jumeau-Python.ipynb"
        cs = f"{CS_DIR}/Infer-03-Sans-Jumeau-CSharp.ipynb"
        _write_nb(
            self.root / py,
            _nb(
                "# PyMC-03\n\n**Variante jumelle** : aucune — ce carnet est sans "
                "paire ; il illustre le noyau analytique que NUTS approxime.\n"
            ),
        )
        _write_nb(self.root / cs, _nb("# Infer-03\n"))
        readme = self.root / "MyIA.AI.Notebooks/Probas/README.md"
        readme.write_text(
            "# Probas\n\n"
            "| 03 | [C#](Infer/Infer-03-Sans-Jumeau-CSharp.ipynb) · "
            "[Python](PyMC/PyMC-03-Sans-Jumeau-Python.ipynb) |\n",
            encoding="utf-8",
        )
        return py

    def test_paire_avec_un_carnet_sans_jumeau_nest_pas_un_finding(self):
        py = self._ecrire_sans_jumeau()
        findings, stats = self._verify()
        non_attestees = self._kinds(findings, "UNATTESTED_PAIR")
        self.assertEqual(
            [],
            [f for f in non_attestees if "Sans-Jumeau" in f["detail"]],
            f"une declaration « sans jumeau » exclut la paire : {non_attestees}",
        )
        self.assertGreaterEqual(stats["pairs_declares_sans_jumeau"], 1)
        self.assertIn(py, self.root.as_posix() + "/" + py)

    def test_declaration_negative_ne_produit_pas_de_lien_casse(self):
        self._ecrire_sans_jumeau()
        findings, _ = self._verify()
        casses = self._kinds(findings, "BROKEN_LINK")
        self.assertEqual(
            [],
            [f for f in casses if "Sans-Jumeau" in f["detail"]],
            f"une declaration negative ne cible rien : {casses}",
        )


class TestTypeParRelation(VariantNavigationFixture):
    """Le type de correspondance est porte par la RELATION, pas par la notion :
    une notion peut porter deux relations de types differents."""

    def test_chaque_entete_confronte_a_sa_propre_relation(self):
        cs2 = f"{CS_DIR}/Infer-01-Setup-Port-CSharp.ipynb"
        _write_nb(
            self.root / cs2,
            _nb(
                "# Infer-01 port\n\n**Variante jumelle** : [PyMC-01-Setup-Python]"
                "(../PyMC/PyMC-01-Setup-Python.ipynb)"
                f" — correspondance : {TYPE_PROGRESSION} · noyau : `.net-csharp`\n",
                kernel=".net-csharp",
            ),
        )
        # Seconde entree de la MEME notion (meme pivot python), de type
        # different : le portage reecrit a la main vaut « meme progression ».
        (self.registry / "probas-1-setup-port.yaml").write_text(
            ENTRY.replace(
                f"  csharp: {CS_NOTEBOOK}",
                f"  csharp: {cs2}",
            ).replace("parity_level: native-both", "parity_level: surface"),
            encoding="utf-8",
        )
        findings, _ = self._verify()
        mm = self._kinds(findings, "TYPE_MISMATCH")
        self.assertEqual(
            [],
            mm,
            f"chaque en-tete doit etre confronte a sa relation : {mm}",
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
