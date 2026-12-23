#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Tests de la porte de derive TTL (#32111 section 2).

Teste la fonction `compare` avec des graphes synthetiques (pas besoin du
catalogue complet) et les codes de sortie du script.
"""
from __future__ import annotations

import json
import os
import sys
import tempfile

import pytest

# Rend scripts/ importable.
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from ci import check_curriculum_ttl_freshness as mod  # noqa: E402


def _write_ttl(path: str, triples: list[tuple]) -> None:
    """Ecrit un TTL minimal avec les triplets donnes (sujet, predicate, objet).

    Les objets sont des litteraux simples pour rester deterministe.
    """
    import rdflib
    from rdflib import Namespace, Literal, URIRef

    g = rdflib.Graph()
    ex = Namespace("https://example.org/")
    for i, (s, p, o) in enumerate(triples):
        g.add((URIRef(f"{ex}s{i}"), URIRef(f"{ex}{p}"), Literal(o)))
    g.serialize(destination=path, format="turtle", encoding="utf-8")


class TestCompareFresh:
    """Le verdict FRESH quand les artefacts sont alignes."""

    def test_byte_identical_is_fresh(self, tmp_path):
        triples = [("a", "p", "1"), ("b", "q", "2")]
        f1 = str(tmp_path / "a.ttl")
        f2 = str(tmp_path / "b.ttl")
        _write_ttl(f1, triples)
        _write_ttl(f2, triples)
        result = mod.compare(f1, f2)
        assert result["verdict"] == "FRESH"
        assert result["byte_identical"] is True

    def test_same_triplets_different_serialization_is_fresh(self, tmp_path):
        """Octets differents mais triplets identiques : FRESH (la comparaison
        autoritative est celle des triplets, pas des octets)."""
        import rdflib
        from rdflib import Namespace, Literal, URIRef

        ex = Namespace("https://example.org/")
        triples = [(URIRef(f"{ex}s{i}"), URIRef(f"{ex}{p}"), Literal(o))
                   for i, (p, o) in enumerate([("p", "1"), ("q", "2")])]

        g1 = rdflib.Graph()
        for t in triples:
            g1.add(t)
        g2 = rdflib.Graph()
        for t in triples:
            g2.add(t)

        f1 = str(tmp_path / "a.ttl")
        f2 = str(tmp_path / "b.ttl")
        g1.serialize(destination=f1, format="turtle", encoding="utf-8")
        # Second serialisation avec un prefixe different -> octets differs.
        g2.bind("ex2", ex, override=True)
        g2.serialize(destination=f2, format="turtle", encoding="utf-8")

        result = mod.compare(f1, f2)
        # Les triplets sont identiques -> FRESH meme si les octets differents.
        assert result["verdict"] == "FRESH"


class TestCompareStale:
    """Le verdict STALE avec le comptage de triplets."""

    def test_different_triplets_is_stale(self, tmp_path):
        f1 = str(tmp_path / "a.ttl")
        f2 = str(tmp_path / "b.ttl")
        _write_ttl(f1, [("a", "p", "1"), ("b", "q", "2")])
        _write_ttl(f2, [("a", "p", "1"), ("c", "r", "3"), ("d", "s", "4")])
        result = mod.compare(f1, f2)
        assert result["verdict"] == "STALE"
        assert result["only_in_committed"] >= 1
        assert result["only_in_fresh"] >= 2

    def test_stale_counts_are_accurate(self, tmp_path):
        """Les comptages de triplets sont exacts."""
        f1 = str(tmp_path / "a.ttl")
        f2 = str(tmp_path / "b.ttl")
        # f1 : 3 triplets. f2 : 2 triplets, 1 commun avec f1.
        _write_ttl(f1, [("a", "p", "1"), ("b", "q", "2"), ("c", "r", "3")])
        _write_ttl(f2, [("a", "p", "1"), ("x", "y", "9"), ("z", "w", "8")])
        result = mod.compare(f1, f2)
        assert result["verdict"] == "STALE"
        # "a p 1" est dans les deux ; les autres non.
        assert result["only_in_committed"] == 2  # b,q,2 et c,r,3
        assert result["only_in_fresh"] == 2      # x,y,9 et z,w,8
        assert result["intersection"] == 1       # a,p,1


class TestRegenerateUsesCronInventory:
    """La generation fraiche utilise le meme inventaire d'interfaces que
    le cron (#33679) : sinon le verdict STALE mesurerait un decalage
    d'option, pas une derive."""

    def test_regenerate_ttl_passes_interfaces(self, tmp_path, monkeypatch):
        captured: dict = {}

        class _FakeProc:
            returncode = 0
            stderr = ""

        def fake_run(argv, **kwargs):
            captured["argv"] = argv
            return _FakeProc()

        monkeypatch.setattr(mod.subprocess, "run", fake_run)
        rc, stderr = mod.regenerate_ttl(str(tmp_path / "fresh.ttl"))
        assert rc == 0
        argv = captured["argv"]
        assert "--interfaces" in argv
        assert argv[argv.index("--interfaces") + 1] == mod.INTERFACES
        assert argv[argv.index("--taxonomy-dir") + 1] == mod.TAXONOMY_DIR


class TestUnmeasurable:
    """Le verdict UNMEASURABLE (exit 2) quand la mesure est impossible."""

    def test_missing_ttl_returns_2(self, tmp_path, monkeypatch):
        """TTL absent -> exit 2 (refus de mesure, pas un vert)."""
        monkeypatch.setattr(mod, "TTL", str(tmp_path / "absent.ttl"))
        monkeypatch.setattr(sys, "argv", ["prog"])
        rc = mod.main()
        assert rc == 2

    def test_generator_failure_returns_2(self, tmp_path, monkeypatch):
        """Generateur en echec -> exit 2."""
        # Cree un TTL committe factice pour passer la precondition.
        ttl_path = str(tmp_path / "ttl.ttl")
        _write_ttl(ttl_path, [("a", "p", "1")])
        monkeypatch.setattr(mod, "TTL", ttl_path)
        monkeypatch.setattr(sys, "argv", ["prog"])
        # Simule un generateur qui echoue.
        monkeypatch.setattr(mod, "regenerate_ttl",
                            lambda temp_path: (1, "SHACL validation failed"))
        rc = mod.main()
        assert rc == 2

    def test_generator_empty_output_returns_2(self, tmp_path, monkeypatch):
        """Generateur exit 0 mais fichier vide -> exit 2."""
        ttl_path = str(tmp_path / "ttl.ttl")
        _write_ttl(ttl_path, [("a", "p", "1")])
        monkeypatch.setattr(mod, "TTL", ttl_path)
        monkeypatch.setattr(sys, "argv", ["prog"])

        def fake_regenerate(temp_path):
            # N'ecrit rien dans temp_path.
            return 0, ""

        monkeypatch.setattr(mod, "regenerate_ttl", fake_regenerate)
        rc = mod.main()
        assert rc == 2


class TestJsonOutput:
    """L'option --json produit une sortie JSON valide."""

    def test_json_stale(self, tmp_path, monkeypatch, capsys):
        ttl_path = str(tmp_path / "ttl.ttl")
        _write_ttl(ttl_path, [("a", "p", "1")])
        monkeypatch.setattr(mod, "TTL", ttl_path)

        fresh_path = str(tmp_path / "fresh.ttl")
        _write_ttl(fresh_path, [("a", "p", "1"), ("b", "q", "2")])

        def fake_regenerate(temp_path):
            # Copie le fichier "fresh" dans temp_path.
            with open(fresh_path, "rb") as src, open(temp_path, "wb") as dst:
                dst.write(src.read())
            return 0, ""

        monkeypatch.setattr(mod, "regenerate_ttl", fake_regenerate)
        monkeypatch.setattr(sys, "argv", ["prog", "--json"])
        rc = mod.main()
        assert rc == 1
        out = capsys.readouterr().out
        data = json.loads(out)
        assert data["verdict"] == "STALE"
        assert data["only_in_fresh"] == 1