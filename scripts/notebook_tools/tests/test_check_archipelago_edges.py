"""Tests de scripts/notebook_tools/check_archipelago_edges.py.

Organe (#28329) : verifie la RECIPROCITE des aretes de l'archipel
« permanente / affectation ». Un lien doit exister dans les deux sens entre
deux membres du manifeste ; une arete a sens unique est un constat.

Couverture visee :

- `extract_links` : filtres de cibles (URL, mailto, ancre seule, KaTeX,
  auto-reference code-as-doc, repertoire, `%`), resolution RELATIVE au
  dossier du fichier source, lecture des seules cellules markdown d'un
  `.ipynb` ;
- `find_unreciprocal` : arete a sens unique signalee, couple reciproque
  silencieux, couple sans lien silencieux ;
- `load_manifest` : lignes vides et commentaires ignores, doublons
  dedoublonnes, ligne sans tabulation acceptee ;
- `main()` : code 2 (membre absent du depot), 1 (constats), 0 (reciproque) ;
- garde substantielle : le manifeste REEL ne cite que des fichiers existants.
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import check_archipelago_edges as mod
from check_archipelago_edges import (
    MANIFEST_DEFAULT,
    _is_checkable_target,
    extract_links,
    find_unreciprocal,
    load_manifest,
    main,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _write_md(path: Path, text: str) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8")
    return path


def _write_manifest(path: Path, lines: list[str]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return path


def _patch_root(monkeypatch, tmp_path: Path) -> Path:
    """Fait lire au module `tmp_path` comme racine du depot.

    Les fonctions lisent le global `REPO_ROOT` a l'appel : le monkeypatch
    fonctionne donc sans toucher au vrai depot. `resolve()` aligne la valeur
    sur ce que `_repo_relative` compare (chemin resolu).
    """
    root = tmp_path.resolve()
    monkeypatch.setattr(mod, "REPO_ROOT", root)
    return root


# ---------------------------------------------------------------------------
# extract_links — filtres de cibles
# ---------------------------------------------------------------------------

class TestExtractLinksFilters:
    """Les cibles qui ne sont pas des fichiers de l'archipel sont ignorees."""

    def test_relative_link_kept(self, tmp_path, monkeypatch):
        """Controle positif : un lien relatif vers un fichier est retenu."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[B](b.md)\n")
        assert extract_links(src) == {"b.md"}

    def test_http_url_ignored(self, tmp_path, monkeypatch):
        """Une URL http(s) n'est pas une arete de l'archipel."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(
            tmp_path / "a.md",
            "[B](https://example.org/b.md)\n"
            "[C](http://example.org/c.md)\n",
        )
        assert extract_links(src) == set()

    def test_mailto_ignored(self, tmp_path, monkeypatch):
        """`mailto:` est filtre des l'extraction."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[Ecrire](mailto:auteur@example.org)\n")
        assert extract_links(src) == set()

    def test_bare_anchor_ignored(self, tmp_path, monkeypatch):
        """Une ancre seule `#section` n'est pas un fichier."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[Section](#section)\n")
        assert extract_links(src) == set()

    def test_katex_empty_label_ignored(self, tmp_path, monkeypatch):
        """Un lien KaTeX a libelle VIDE n'est pas une arete."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[](b.md)\n")
        assert extract_links(src) == set()

    def test_code_as_doc_self_reference_ignored(self, tmp_path, monkeypatch):
        """`[Theorem.cs](Theorem.cs)` est un renvoi de code, pas une arete."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[Theorem.cs](Theorem.cs)\n")
        assert extract_links(src) == set()

    def test_directory_target_ignored(self, tmp_path, monkeypatch):
        """Une cible de repertoire (suffixe `/`) est ignoree."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[Dossier](sous-dossier/)\n")
        assert extract_links(src) == set()

    def test_percent_target_ignored(self, tmp_path, monkeypatch):
        """Une cible contenant `%` (URL-encodee) est ignoree."""
        _patch_root(monkeypatch, tmp_path)
        src = _write_md(tmp_path / "a.md", "[B](nom%20encode.md)\n")
        assert extract_links(src) == set()

    def test_is_checkable_target_direct(self):
        """Le predicat est verifiable directement, sans passer par un fichier."""
        assert _is_checkable_target("b.md", "B") is True
        assert _is_checkable_target("b.md", "") is False
        assert _is_checkable_target("", "B") is False
        assert _is_checkable_target("https://x.org/b.md", "B") is False
        assert _is_checkable_target("sous-dossier/", "B") is False
        assert _is_checkable_target("b%20.md", "B") is False


# ---------------------------------------------------------------------------
# extract_links — resolution relative et lecture .ipynb
# ---------------------------------------------------------------------------

class TestExtractLinksResolution:
    """Le chemin rendu est POSIX et relatif a la racine du depot."""

    def test_relative_resolution_from_source_directory(self, tmp_path, monkeypatch):
        """Un lien `../` est resolu depuis le dossier du fichier source.

        Le lien est ecrit dans `series/a.md` et pointe vers `other/b.md` :
        la resolution doit produire `other/b.md`, pas `series/other/b.md`.
        """
        root = _patch_root(monkeypatch, tmp_path)
        _write_md(root / "other" / "b.md", "# B\n")
        src = _write_md(root / "series" / "a.md", "[B](../other/b.md)\n")
        assert extract_links(src) == {"other/b.md"}

    def test_anchor_suffix_stripped_from_target(self, tmp_path, monkeypatch):
        """`b.md#section` est resolu vers `b.md` (fragment ignore)."""
        root = _patch_root(monkeypatch, tmp_path)
        _write_md(root / "b.md", "# B\n")
        src = _write_md(root / "a.md", "[B](b.md#section)\n")
        assert extract_links(src) == {"b.md"}

    def test_link_outside_repo_dropped(self, tmp_path, monkeypatch):
        """Une cible hors de la racine du depot n'est pas rendue."""
        root = _patch_root(monkeypatch, tmp_path)
        outside = tmp_path.parent / "hors-depot.md"
        _write_md(outside, "# hors\n")
        src = _write_md(root / "a.md", "[Hors](../hors-depot.md)\n")
        assert extract_links(src) == set()

    def test_ipynb_reads_markdown_cells_only(self, tmp_path, monkeypatch):
        """Pour un `.ipynb`, seules les cellules markdown portent des aretes."""
        root = _patch_root(monkeypatch, tmp_path)
        nb = {
            "cells": [
                {"cell_type": "markdown", "source": ["Voir [B](b.md).\n"]},
                {"cell_type": "code", "source": ["# [C](c.md)\n"], "outputs": []},
            ],
            "metadata": {},
            "nbformat": 4,
            "nbformat_minor": 5,
        }
        nb_path = root / "a.ipynb"
        nb_path.write_text(json.dumps(nb), encoding="utf-8")
        assert extract_links(nb_path) == {"b.md"}


# ---------------------------------------------------------------------------
# find_unreciprocal
# ---------------------------------------------------------------------------

class TestFindUnreciprocal:
    """Une arete = au moins une direction ; un constat = une seule direction."""

    def test_one_way_edge_reported(self):
        """A -> B sans B -> A : un constat nomme from/to/missing."""
        findings = find_unreciprocal({"a.md": {"b.md"}, "b.md": set()})
        assert findings == [
            {"from": "a.md", "to": "b.md", "missing": "b.md -> a.md"}
        ]

    def test_reciprocal_pair_silent(self):
        """A <-> B : aucune arete manquante."""
        findings = find_unreciprocal({"a.md": {"b.md"}, "b.md": {"a.md"}})
        assert findings == []

    def test_pair_without_any_link_silent(self):
        """Un couple sans aucun lien n'est pas une arete : pas de constat."""
        findings = find_unreciprocal({"a.md": set(), "b.md": set()})
        assert findings == []

    def test_member_missing_from_adjacency_not_compared(self):
        """Seules les CLES de l'adjacence sont comparees.

        `build_adjacency` ne pose une cle que pour un membre dont le fichier
        existe, et `main` sort en 2 des qu'un membre manque : en pratique
        l'adjacence porte donc tous les membres. Ce test epingle le contrat
        reel du predicat — une cible qui n'est pas une cle n'est pas comparee
        (pas d'exception, pas de constat fabrique).
        """
        assert find_unreciprocal({"a.md": {"b.md"}}) == []


# ---------------------------------------------------------------------------
# load_manifest
# ---------------------------------------------------------------------------

class TestLoadManifest:
    """Lecture TSV : commentaires, lignes vides, doublons, ligne sans tab."""

    def test_empty_lines_and_comments_ignored(self, tmp_path):
        """Lignes vides et commentaires (`#`) ne sont pas des membres."""
        tsv = _write_manifest(tmp_path / "m.tsv", [
            "# commentaire",
            "",
            "   ",
            "a/b.md\tLibelle B",
        ])
        assert load_manifest(tsv) == [("a/b.md", "Libelle B")]

    def test_duplicate_paths_deduplicated(self, tmp_path):
        """Un meme chemin repete ne produit qu'un membre (premiere occurrence)."""
        tsv = _write_manifest(tmp_path / "m.tsv", [
            "a/b.md\tPremier",
            "a/b.md\tSecond",
        ])
        assert load_manifest(tsv) == [("a/b.md", "Premier")]

    def test_line_without_tab_accepted(self, tmp_path):
        """Une ligne sans tabulation est acceptee, libelle vide."""
        tsv = _write_manifest(tmp_path / "m.tsv", ["c/d.md"])
        assert load_manifest(tsv) == [("c/d.md", "")]

    def test_backslashes_normalised_to_posix(self, tmp_path):
        """Un chemin Windows est normalise en separateur POSIX."""
        tsv = _write_manifest(tmp_path / "m.tsv", ["a\\b\\c.md\tC"])
        assert load_manifest(tsv) == [("a/b/c.md", "C")]


# ---------------------------------------------------------------------------
# main() — codes de sortie
# ---------------------------------------------------------------------------

class TestMainExitCodes:
    """Les trois codes documentes par l'organe : 2, 1, 0."""

    def test_missing_member_returns_2(self, tmp_path, monkeypatch):
        """Un membre du manifeste absent du depot = erreur d'instrument (2)."""
        _patch_root(monkeypatch, tmp_path)
        tsv = _write_manifest(tmp_path / "m.tsv", ["absent/nulle-part.md\tAbsent"])
        assert main(["--manifest", str(tsv)]) == 2

    def test_unreciprocal_edge_returns_1(self, tmp_path, monkeypatch):
        """Une arete a sens unique entre deux membres existants (1)."""
        root = _patch_root(monkeypatch, tmp_path)
        _write_md(root / "a.md", "[B](b.md)\n")
        _write_md(root / "b.md", "# B sans retour\n")
        tsv = _write_manifest(root / "m.tsv", [
            "a.md\tA",
            "b.md\tB",
        ])

        # `build_adjacency` fige `root=REPO_ROOT` comme defaut a la definition :
        # on force le root patché pour que l'adjacence lise `tmp_path`.
        original = mod.build_adjacency
        monkeypatch.setattr(
            mod,
            "build_adjacency",
            lambda members, root=None: original(members, root=mod.REPO_ROOT),
        )
        assert main(["--manifest", str(tsv)]) == 1

    def test_reciprocal_edges_return_0(self, tmp_path, monkeypatch):
        """Deux membres sans aucun lien : rien a signaler (0)."""
        root = _patch_root(monkeypatch, tmp_path)
        _write_md(root / "a.md", "# A\n")
        _write_md(root / "b.md", "# B\n")
        tsv = _write_manifest(root / "m.tsv", ["a.md\tA", "b.md\tB"])

        original = mod.build_adjacency
        monkeypatch.setattr(
            mod,
            "build_adjacency",
            lambda members, root=None: original(members, root=mod.REPO_ROOT),
        )
        assert main(["--manifest", str(tsv)]) == 0

    def test_missing_manifest_returns_2(self, tmp_path):
        """Un manifeste introuvable est une erreur d'instrument (2)."""
        assert main(["--manifest", str(tmp_path / "absent.tsv")]) == 2

    def test_json_output_carries_findings(self, tmp_path, monkeypatch, capsys):
        """`--json` rend un objet machine avec le compte des constats."""
        root = _patch_root(monkeypatch, tmp_path)
        _write_md(root / "a.md", "[B](b.md)\n")
        _write_md(root / "b.md", "# B\n")
        tsv = _write_manifest(root / "m.tsv", ["a.md\tA", "b.md\tB"])

        original = mod.build_adjacency
        monkeypatch.setattr(
            mod,
            "build_adjacency",
            lambda members, root=None: original(members, root=mod.REPO_ROOT),
        )
        rc = main(["--manifest", str(tsv), "--json"])
        payload = json.loads(capsys.readouterr().out)
        assert rc == 1
        assert payload["unreciprocal_count"] == 1
        assert payload["unreciprocal"][0]["missing"] == "b.md -> a.md"


# ---------------------------------------------------------------------------
# Garde substantielle — le manifeste REEL ne cite que des fichiers existants
# ---------------------------------------------------------------------------

class TestRealManifest:
    """Ce test lit le VRAI depot : il rougit si un chemin du manifeste est faux.

    Il depend volontairement du checkout reel (pas de `tmp_path`) : c'est la
    garde qui empeche un manifeste mal orthographie de rendre l'organe
    silencieusement inerte (un membre absent est ecarte de l'adjacence).
    """

    def test_default_manifest_exists(self):
        """Le manifeste par defaut est bien present dans le depot."""
        assert MANIFEST_DEFAULT.is_file()

    def test_every_manifest_member_exists(self):
        """Chaque chemin du manifeste reel designe un fichier du depot."""
        members = load_manifest(MANIFEST_DEFAULT)
        assert members, "le manifeste reel ne doit pas etre vide"
        absent = [
            rel for rel, _ in members if not (mod.REPO_ROOT / rel).is_file()
        ]
        assert absent == [], f"membres absents du depot : {absent}"

    def test_manifest_paths_are_posix_relative(self):
        """Les chemins du manifeste sont relatifs (jamais absolus, sans `\\`)."""
        for rel, _ in load_manifest(MANIFEST_DEFAULT):
            assert not Path(rel).is_absolute(), rel
            assert "\\" not in rel, rel
