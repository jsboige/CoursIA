"""Tests for scripts/notebook_tools/check_pr_palier.py

Issue #32039 (trou T5 de #31426) -- CONTROLE POSITIF OBLIGATOIRE : un organe
advisory qui ne peut pas rougir est vert pour la mauvaise raison (#8680,
#8782). Ces tests prouvent que le palier-manquant est reellement detecte (un
carnet dont le premier exercice n'a ni exemple guide ni cellule intermediaire
devant est signale) et que l'organe consomme la detection d'exercices de
`count_exercises` / `exercises_count_decision` au lieu de la reimplementer.

Fonctions pures sur des carnets tmp_path -- aucune E/S sur le depot reel.
"""

import json
import sys
from pathlib import Path

import pytest

_tools_dir = str(Path(__file__).resolve().parent.parent)
if _tools_dir not in sys.path:
    sys.path.insert(0, _tools_dir)

import check_pr_palier as cpp  # noqa: E402


def _write_nb(path: Path, cells: list[dict]) -> Path:
    nb = {"cells": cells, "metadata": {}, "nbformat": 4, "nbformat_minor": 5}
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


def _split_source(source: str) -> list[str]:
    if not source:
        return []
    return source.splitlines(keepends=True)


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": _split_source(source), "metadata": {}}


def _code(source: str) -> dict:
    return {
        "cell_type": "code",
        "source": _split_source(source),
        "metadata": {},
        "execution_count": None,
        "outputs": [],
    }


def _stub() -> dict:
    """A student stub: a `# TODO etudiant` comment over a `pass` body."""
    return _code("# TODO etudiant\npass")


# ---------------------------------------------------------------------------
# CONTROLE POSITIF -- le palier-manquant peut etre signale.
# ---------------------------------------------------------------------------


class TestPositiveControl:
    def test_exercise_without_palier_is_flagged(self, tmp_path):
        """Un exercice sans exemple guide ni cellule intermediaire devant est
        signale : le controle positif de #32039 (un organe qui ne rougit jamais
        est vert pour la mauvaise raison)."""
        cells = [
            _md("# Cours de theorie des jeux"),
            _md("### Exercice 1 : calculer l'equilibre de Nash"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "GameTheory-Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 1
        v = result.paliers_manquants[0]
        assert v.status == "palier_manquant"
        assert v.kind == "standard"
        assert "Exercice 1" in v.first_exercise_preview or v.first_exercise_cell >= 0

    def test_exercise_with_bare_imports_only_is_flagged(self, tmp_path):
        """Des imports purs ne sont PAS un palier : un carnet qui saute de la
        configuration directe a l'exercice n'a pas de cellule intermediaire."""
        cells = [
            _md("# Cours"),
            _code("import numpy as np\nfrom typing import List"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 1

    def test_bare_example_title_without_body_is_flagged(self, tmp_path):
        """Un titre « Exemple » NU (sans corps) ne suffit pas au palier.
        Retirer le contenu de l'exemple guide laisse titre + stub : cela doit
        etre signale, pas OK (review ai-01 du 16/12, point 1 : temoin negatif
        « titre sans corps » -- la branche exemple exige un CONTENU non vide
        sous le titre, `check_pr_palier._example_with_body`)."""
        cells = [
            _md("# Cours"),
            _md("### Exemple : demonstration pas a pas"),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 1
        assert result.paliers_manquants[0].status == "palier_manquant"


# ---------------------------------------------------------------------------
# VRAI NEGATIF -- le palier est satisfait, aucun finding.
# ---------------------------------------------------------------------------


class TestTrueNegative:
    def test_guided_example_before_exercise_is_ok(self, tmp_path):
        """Un exemple guide avec corps (en-tete « Exemple » + contenu sous le
        titre + cellule de calcul) devant l'exercice satisfait le palier :
        aucun finding. Un titre nu sans corps ne satisfait plus le palier
        (temoin negatif `test_bare_example_title_without_body_is_flagged`,
        review ai-01 16/12 point 1)."""
        cells = [
            _md("# Cours"),
            _md("### Exemple : demonstration pas a pas\n\nCette exemple montre le calcul pas a pas."),
            _code("x = 1 + 1\nprint(x)"),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1
        assert result.ok[0].status == "ok"

    def test_example_body_without_credit_satisfies_palier(self, tmp_path):
        """Frontiere documentee (review ai-01 16/12 point 1) : le CONTENU sous
        le titre est le critere, pas l'attribution `#NNNN` -- un exemple guide
        sans attribution (comme le guide GROTH-04 de #32510) satisfait la
        branche exemple ; la convention d'attribution porte sur la tracabilite,
        pas sur la valeur pedagogique."""
        cells = [
            _md("# Cours"),
            _md("### Exemple : demonstration pas a pas\n\nCette exemple montre le calcul etape par etape."),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_intermediate_worked_cell_before_exercise_is_ok(self, tmp_path):
        """Une cellule de code travaillee (ni stub, ni exercice, ni import)
        devant l'exercice satisfait le palier, meme sans en-tete « Exemple »."""
        cells = [
            _md("# Cours"),
            _code("def double(v):\n    return v * 2\n\nprint(double(3))"),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_notebook_without_exercise_is_ok(self, tmp_path):
        """Un carnet sans exercice n'a pas de palier a exiger : aucun finding
        (le titre evite le mot « exercice », cf. controle positif #8814)."""
        nb = _write_nb(tmp_path / "Demo.ipynb", [_md("# Demonstration"), _code("print(1)")])
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1
        assert "0 section" in result.ok[0].detail


# ---------------------------------------------------------------------------
# FORMES #32500 -- exemple deja present : code + lecture, pas a pas dans la consigne.
# ---------------------------------------------------------------------------


class TestWorkedCodeWithReading:
    """Forme 1 (decision coordinateur du 24/12, #32500) : une cellule de code
    suivie immediatement de sa lecture satisfait le palier, meme quand le
    code seul est classe stub (mesure : `#eval` Lean de 3-4 lignes)."""

    def test_horizontal_rule_before_reading_label_is_ignored(self):
        cell = _md("***\n## Transition : lecture de la sortie\n\nLa sortie montre le résultat.")
        assert cpp._is_reading_cell(cell) is True

    def test_next_section_heading_is_not_a_reading(self):
        cell = _md("## 6. Section suivante\n\nCette section présente la suite.")
        assert cpp._is_reading_cell(cell) is False

    def test_code_exercise_index_is_not_credited_as_worked_code(self):
        cells = [
            _md("# Cours"),
            _code("print('énoncé de l’exercice')"),
            _md("### Lecture du résultat\n\nCette sortie est affichée."),
            _md("### Exercice 1 : à vous"),
            _stub(),
        ]
        assert cpp._palier_before(cells, 3, "python", {1}) == (None, None)

    def test_interpretation_of_an_exercise_cell_is_not_credited(self, tmp_path):
        """Forme de SC-26 avant son enrichissement (#34415), recopiée ici :
        la lecture d'une cellule à compléter, séparée d'elle par une
        transition, ne vaut pas exemple guidé.

        Le carnet est écrit dans le test. Le lire dans le dépôt ferait échouer
        le test le jour où le carnet est corrigé (#34649)."""

        def partie(numero: int, titre: str, code: str) -> list[dict]:
            return [
                _md(f"***\n\n## Partie {numero} : {titre}\n\nUtilisez Paillier."),
                _code(f"# Partie {numero}: {titre}\n\n{code}"),
                _md("***\n\n## Transition : vers la suite\n\nLa partie suivante..."),
                _md(
                    "### Interprétation : structure attendue\n\n"
                    "**Ce que produit la cellule** : un message d'exercice."
                ),
            ]

        contrat = (
            'CONTRAT = """\ncontract Vote {\n    // TODO: definir la structure\n}\n"""\n\n'
            'print("Completez le contrat ci-dessus")'
        )
        stub = 'pass  # Etape: a implementer\nprint("Exercice a completer")'
        cells = [
            _md("# Projet final"),
            *partie(1, "Contrat", contrat),
            *partie(2, "Chiffrement", stub),
            *partie(3, "Preuve", stub),
            *partie(4, "Integration", stub),
        ]
        nb = _write_nb(tmp_path / "projet-final.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert [finding.first_exercise_cell for finding in result.paliers_manquants] == [
            6,
            10,
            14,
        ]

    def test_lean_eval_with_lecture_is_ok(self, tmp_path):
        cells = [
            _md("# Cours"),
            _code("#eval leafWords sf4"),
            _md("**Lecture** — `sf4` est un code préfixe saturé : les feuilles portent le poids."),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Compression-01b.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_trace_with_lecture_heading_is_ok(self, tmp_path):
        cells = [
            _md("# Cours"),
            _code("def s0():\n    return 0\n\n#eval s0()"),
            _md("### Lecture de la trace\n\n- etat 0 : somme 0, offre 0.\n- etat 1 : somme 1."),
            _md("## Exercices"),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "SC-07c.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_code_followed_by_bare_heading_is_flagged(self, tmp_path):
        """Temoin negatif : code suivi d'un titre NU sans corps -- pas de
        lecture, pas de palier."""
        cells = [
            _md("# Cours"),
            _code("#eval leafWords sf4"),
            _md("### Résumé"),
            _md("### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 1
        assert result.paliers_manquants[0].status == "palier_manquant"


class TestInCellPasAPas:
    """Forme 2 (decision coordinateur du 24/12, #32500) : le pas a pas est
    redige dans la cellule de consigne elle-meme, avant le titre Exercice."""

    def test_lecture_before_exercise_heading_is_ok(self, tmp_path):
        cells = [
            _md("# Cours"),
            _md("**Lecture** — `full 3` est l'arbre complet : la somme de Kraft vaut 1.\n\n### Exercice 1 : prédire avant d'exécuter"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Compression-01b.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_numbered_steps_before_heading_is_ok(self, tmp_path):
        cells = [
            _md("# Cours"),
            _md("1. Déplier `supplyInvariant` pour obtenir le but.\n2. Déplier `s0` puis `simp`.\n\n### Exercice 1 : certifier l'invariant"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "SC-07c.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.ok) == 1

    def test_single_instruction_line_before_heading_is_flagged(self, tmp_path):
        """Temoin negatif : une seule ligne d'instruction avant le titre ne
        satisfait pas le palier (pas de pas a pas redige)."""
        cells = [
            _md("# Cours"),
            _md("Faites X.\n\n### Exercice 1 : a vous"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 1
        assert result.paliers_manquants[0].status == "palier_manquant"


# ---------------------------------------------------------------------------
# FAUX POSITIF MESURE -- cellule travaillee non-Python classee a tort en stub.
# ---------------------------------------------------------------------------


class TestWorkedCellNotMistakenForStub:
    """Regression #32039 : `is_stub_code` peut classe une cellule TRAVAILLEE en
    stub quand un marqueur de placeholder incident (`return None` d'un controle
    de bornes) matche un STUB_PATTERN et que son gate `_body_computes_result`
    ne reconnait pas le calcul de resultat de la langue (mesure : Rust,
    Search-03d cellule 2, 106 lignes effectives). Le palier ne doit pas produire
    de faux positif sur ces cellules."""

    def test_worked_rust_cell_with_return_none_is_intermediate(self):
        """Une cellule Rust travaillee dont un controle de bornes contient
        `return None` est un palier, pas un stub (langue = rust)."""
        source = "\n".join(
            [
                "fn solve(grid: &Vec<Vec<Option<i64>>>) -> Option<i64> {",
                "    let rows = grid.len();",
                "    let cols = grid[0].len();",
                "    for r in 0..rows {",
                "        for c in 0..cols {",
                "            if r < 0 || r >= rows || c < 0 || c >= cols {",
                "                return None;",
                "            }",
                "            let val = grid[r][c];",
                "            if val.is_none() {",
                "                continue;",
                "            }",
                "        }",
                "    }",
                "    None",
                "}",
            ]
        )
        assert cpp._is_intermediate_cell(source, "rust") is True

    def test_non_python_override_is_language_gated(self, monkeypatch):
        """La surcharge est conditionnee a la langue : une cellule longue dont
        `is_stub_code` dit stub n'est un palier que si la langue est non-Python.
        En Python, `is_stub_code` est fiable (une garde de setup `X = None`
        n'est pas un palier -- mesure SC-26)."""
        monkeypatch.setattr(cpp, "is_stub_code", lambda source: True)
        long_cell = "\n".join(f"x{i} = {i}" for i in range(10))
        # Non-Python : code substantiel -> palier.
        assert cpp._is_intermediate_cell(long_cell, "rust") is True
        # Python : is_stub_code fiable -> pas de surcharge, reste un stub.
        assert cpp._is_intermediate_cell(long_cell, "python") is False
        # Langue inconnue -> traitee comme Python (conservateur).
        assert cpp._is_intermediate_cell(long_cell, "") is False

    def test_compact_stub_still_excluded(self, monkeypatch):
        """L'espace d'ecriture compact (<= 4 lignes) reste exclu meme en
        non-Python : la correction ne renverse pas les vrais stubs."""
        monkeypatch.setattr(cpp, "is_stub_code", lambda source: True)
        assert cpp._is_intermediate_cell("pass", "rust") is False
        assert cpp._is_intermediate_cell("# TODO etudiant\npass", "rust") is False
        assert cpp._is_intermediate_cell("return None", "rust") is False


# ---------------------------------------------------------------------------
# EXEMPTIONS CONSOMMEES -- le corpus de count_exercises, pas reimplemente.
# ---------------------------------------------------------------------------


class TestExemptionsConsumed:
    def test_artifact_notebook_is_out_of_corpus(self, tmp_path):
        """Un artefact de recherche (seuil None = hors corpus) est exempte : le
        palier ne lui est pas exige, meme s'il portait un exercice. Prouve que
        l'organe consomme la frontiere d'exemption de `classify_notebook`
        (threshold is None) au lieu de la reimplementer."""
        cells = [
            _md("# Recherche"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "research.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.paliers_manquants) == 0
        assert len(result.out_of_corpus) == 1
        assert result.out_of_corpus[0].kind == "artifact"

    def test_setup_notebook_stays_in_corpus(self, tmp_path):
        """Un carnet setup reste DANS le corpus (seuil 0, pas None) : la
        frontiere d'exemption du palier est `threshold is None`, pas le genre.
        Documente la frontiere consommée de `classify_notebook`."""
        cells = [_md("# Setup"), _code("import sys\nprint(sys.version)")]
        nb = _write_nb(tmp_path / "01-Setup-Env.ipynb", cells)
        result = cpp.check_notebooks([nb])
        assert len(result.out_of_corpus) == 0
        assert len(result.ok) == 1
        assert result.ok[0].kind == "setup"


# ---------------------------------------------------------------------------
# ERREUR DE PARSE -- « je n'ai pas pu mesurer » != « palier manquant ».
# ---------------------------------------------------------------------------


class TestParseError:
    def test_unparseable_notebook_is_not_a_palier_finding(self, tmp_path):
        """Un carnet illisible va dans parse_errors, jamais dans
        paliers_manquants (cf. #8819 : deux etats, deux labels)."""
        bad = tmp_path / "Broken.ipynb"
        bad.write_text("{not json", encoding="utf-8")
        result = cpp.check_notebooks([bad])
        assert len(result.paliers_manquants) == 0
        assert len(result.parse_errors) == 1
        assert result.parse_errors[0].status == "parse_error"


# ---------------------------------------------------------------------------
# RATCHET -- le stock herite n'est pas attribue a la PR.
# ---------------------------------------------------------------------------


class TestRatchet:
    def test_inherited_finding_is_not_attributed(self, tmp_path, monkeypatch):
        """Un palier-manquant deja present a la base (memme identite) est du
        stock herite : il ne porte pas le label de la PR."""
        cells = [
            _md("# Cours"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        head_findings, _ = cpp._notebook_palier_findings(nb)
        assert len(head_findings) == 1
        # La base rend la MEME identite -> herite.
        monkeypatch.setattr(
            cpp, "_base_findings", lambda path, base_ref: list(head_findings)
        )
        result = cpp.check_notebooks([nb], base_ref="base-ref", ratchet=True)
        assert len(result.paliers_manquants) == 0
        assert len(result.ratchet_inherited) == 1

    def test_new_finding_is_attributed(self, tmp_path, monkeypatch):
        """Un palier-manquant absent de la base (identite nouvelle) est
        rapporte comme NOUVEAU."""
        cells = [
            _md("# Cours"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        # La base ne rend AUCUNE identite -> le finding de la tete est neuf.
        monkeypatch.setattr(cpp, "_base_findings", lambda path, base_ref: [])
        result = cpp.check_notebooks([nb], base_ref="base-ref", ratchet=True)
        assert len(result.paliers_manquants) == 1
        assert len(result.ratchet_inherited) == 0

    def test_finding_identity_is_position_independent(self):
        """L'identite d'un finding (titre de section + apercu) ne depend pas de
        la position : deux findings au meme titre/apercu sont la meme entite."""
        a = cpp.PalierVerdict(path="x.ipynb", section_title="Exercices", first_exercise_preview="Exercice 1")
        b = cpp.PalierVerdict(path="x.ipynb", section_title="Exercices", first_exercise_preview="Exercice 1")
        c = cpp.PalierVerdict(path="x.ipynb", section_title="Exercices", first_exercise_preview="Exercice 2")
        assert cpp._finding_identity(a) == cpp._finding_identity(b)
        assert cpp._finding_identity(a) != cpp._finding_identity(c)


# ---------------------------------------------------------------------------
# ADVISORY -- sortie toujours 0.
# ---------------------------------------------------------------------------


class TestAdvisory:
    def test_main_always_exits_zero(self, tmp_path, capsys):
        """Meme avec un palier-manquant, `main` rend 0 (advisory) : le signal
        est le label, pas le code de sortie."""
        cells = [
            _md("# Cours"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        rc = cpp.main(["--paths", str(nb)])
        assert rc == 0

    def test_json_payload_carries_the_label(self, tmp_path, capsys):
        """Le payload JSON porte le label `palier-manquant` avec son compte."""
        cells = [
            _md("# Cours"),
            _md("### Exercice 1 : sujet"),
            _stub(),
        ]
        nb = _write_nb(tmp_path / "Lesson.ipynb", cells)
        rc = cpp.main(["--paths", str(nb), "--json"])
        assert rc == 0
        out = capsys.readouterr().out
        payload = json.loads(out)
        assert payload["labels"]["palier_manquant"]["name"] == "palier-manquant"
        assert payload["labels"]["palier_manquant"]["count"] == 1