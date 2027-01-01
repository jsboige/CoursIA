"""Tests for scripts/notebook_tools/scan_enrich_quality.py.

Lock in the calibration of the enrich-wave defect scanner (CoursIA #13410,
roo-extensions #3374): every check reproduces a defect class documented in
the 2026-09-01 NanoClaw aggregate, and the legitimate patterns it must NOT
flag (accent gains, code-index anchors, scaffolding fences, quoted outputs,
tails of longer sums) stay silent.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from scan_enrich_quality import (  # noqa: E402
    scan_anchors,
    scan_arithmetic,
    scan_diacritics,
    scan_href,
    scan_numbers,
    scan_phantom,
    scan_solution_leak,
    scan_survival,
)
import enrich_quality_ci  # noqa: E402


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _code(source: str, outputs: list[dict] | None = None) -> dict:
    return {"cell_type": "code", "source": [source], "execution_count": 1,
            "outputs": outputs or []}


def _out_text(text: str) -> dict:
    return {"output_type": "stream", "name": "stdout", "text": [text]}


def _md(source: str) -> dict:
    return {"cell_type": "markdown", "source": [source]}


def _cats(findings: list[dict]) -> set[str]:
    return {f["category"] for f in findings}


# ---------------------------------------------------------------------------
# Class (f): anchors
# ---------------------------------------------------------------------------

class TestAnchors:
    def test_oor_anchor_fires_high(self):
        # 2 code cells; code[5] cannot exist in any space.
        cells = [_md("# Titre"), _code("1+1"), _md("Interpretation code[5]")]
        assert _cats(scan_anchors(cells)) == {"ANCHOR_OOR"}
        assert scan_anchors(cells)[0]["severity"] == "HIGH"

    def test_absolute_landing_on_markdown_fires_med(self):
        # code[4] is in code-index range (5 code cells) but resolves far from
        # this markdown AND absolute cell 4 is an inserted markdown cell --
        # the #14161 signature.
        cells = [_md("# Titre"), _code("a"), _md("interp de code[4]"),
                 _md("inseree"), _md("inseree"), _code("b"), _code("c"),
                 _code("d"), _code("e")]
        f = scan_anchors(cells)
        assert "ANCHOR_ABS_MD" in _cats(f)
        assert all(x["severity"] == "MED" for x in f if x["category"] == "ANCHOR_ABS_MD")

    def test_correct_code_index_anchor_is_silent(self):
        # code[0] = the code cell right before this markdown: healthy under
        # the imposed convention, even though absolute cell 0 is the title.
        cells = [_md("# Titre"), _code("a"), _md("interp de code[0]")]
        assert scan_anchors(cells) == []

    def test_oor_label_reports_the_actual_carrier_state(self):
        # #17875 second defaut : le libelle abs_state etait binaire
        # ("markdown" / "out of notebook") -- une cellule de code PRESENTE a
        # l'index absolu etait annoncee "out of notebook". Le libelle doit
        # rendre l'etat reel du porteur : code existant, markdown, ou
        # reellement au-dela du carnet.
        # code_abs = [1, 2, 3], n_code = 3 : code[3] est OOR et la cellule
        # absolue 3 EXISTE (code).
        code_carrier = [_md("voir code[3]"), _code("a"), _code("b"), _code("c")]
        msg = scan_anchors(code_carrier)[0]["message"]
        assert "absolute cell 3 is a code cell" in msg
        assert "out of notebook" not in msg
        # code_abs = [1, 4, 5], n_code = 3 : code[3] est OOR, la cellule
        # absolue 3 est du markdown (ancre pensee au layout MAIN).
        md_carrier = [_md("voir code[3]"), _code("a"), _md("p"), _md("q"),
                      _code("b"), _code("c")]
        assert "absolute cell 3 is markdown" in scan_anchors(md_carrier)[0]["message"]
        # n = 6, n_code = 3 : code[9] est OOR et l'index absolu depasse le carnet.
        beyond = [_md("voir code[9]"), _code("a"), _code("b"), _code("c"),
                  _md("pied"), _md("fin")]
        assert "absolute cell 9 is out of notebook" in scan_anchors(beyond)[0]["message"]


# ---------------------------------------------------------------------------
# Class (c): diacritics
# ---------------------------------------------------------------------------

class TestDiacritics:
    def test_massive_loss_fires_high(self):
        base = [_md("La théorie de l'apprentissage pédagogique était mesurée. " * 4)]
        head = [_md("La theorie de l'apprentissage pedagogique etait mesuree. " * 4)]
        f = scan_diacritics(head, base)
        assert _cats(f) == {"DIACRITICS_LOSS"} and f[0]["severity"] == "HIGH"

    def test_gain_is_silent(self):
        base = [_md("theorie mesuree")]
        head = [_md("théorie mesurée élégamment")]
        assert scan_diacritics(head, base) == []

    def test_small_base_is_silent(self):
        base = [_md("théorie")]
        head = [_md("theorie")]
        assert scan_diacritics(head, base) == []

    def test_removed_content_is_silent(self):
        # #14795: a PR that splits accented cells out of a notebook collapses
        # the file total (375 -> 96 chars) while every SURVIVING line keeps
        # its accents -- removal is not de-accentation, must stay silent.
        kept = ["La théorie de l'apprentissage était mesurée.",
                "L'équilibre décrit un comportement décentralisé."]
        base = [_md(kept[0]), _md("Le point de désaccord dérive, mesuré sur γ."),
                _md(kept[1]), _md("Sensibilité κ paramétrée par défaut.")]
        head = [_md(kept[0]), _md(kept[1])]
        assert scan_diacritics(head, base) == []

    def test_surviving_deaccented_line_fires(self):
        # Same split, but one surviving line came back de-accented: the
        # skeleton matches, the accents are gone -- the real class (c) defect.
        base = [_md("La théorie de l'apprentissage était mesurée."),
                _md("Le point de désaccord dérive, mesuré sur γ.")]
        head = [_md("La theorie de l'apprentissage etait mesuree."),
                _md("Le point de désaccord dérive, mesuré sur γ.")]
        f = scan_diacritics(head, base)
        assert _cats(f) == {"DIACRITICS_LOSS"} and f[0]["severity"] == "MED"


# ---------------------------------------------------------------------------
# Class (b): survival
# ---------------------------------------------------------------------------

class TestSurvival:
    def test_rewrite_fires_high(self):
        line = "Cette ligne originale substantielle doit survivre."
        base = [_md("\n".join([line] * 10))]
        head = [_md("Texte entierement reecrit sans rapport avec l'original. " * 5)]
        f = scan_survival(head, base)
        assert _cats(f) == {"MD_REWRITE"} and f[0]["severity"] == "HIGH"

    def test_extension_is_silent(self):
        line = "Cette ligne originale substantielle doit survivre."
        base = [_md("\n".join([line] * 6))]
        head = [_md("\n".join([line] * 6 + ["Nouvelle interpretation ajoutee par l'enrichissement."]))]
        assert scan_survival(head, base) == []


# ---------------------------------------------------------------------------
# Class (e): hrefs
# ---------------------------------------------------------------------------

class TestHrefs:
    def test_broken_relative_href_fires(self, tmp_path):
        (tmp_path / "Series").mkdir()
        nb = tmp_path / "Series" / "nb.ipynb"
        cells = [_md("Voir [l'annexe](../Other/target.ipynb) pour la suite.")]
        f = scan_href(nb, cells, tmp_path)
        assert _cats(f) == {"HREF_MISSING"} and f[0]["severity"] == "HIGH"

    # #17187 : une formule modale dans un code-span n'est pas un lien markdown
    # -- mesure sur #17122 (8 FP HREF_MISSING, verdict Hermes po-2026).
    def test_modal_formula_in_codespan_is_silent(self, tmp_path):
        (tmp_path / "Series").mkdir()
        nb = tmp_path / "Series" / "nb.ipynb"
        table = ("| Formule | Lecture |\n"
                 "|---|---|\n"
                 "| `[]((p => q)) => []((q))` | ce qui est necessaire est suffisant |\n"
                 "| `<>(p` | possible en p |\n"
                 "| `[](p => q) => <>((p` | combine |")
        f = scan_href(nb, [_md(table)], tmp_path)
        assert f == []

    def test_link_inside_fence_is_silent(self, tmp_path):
        (tmp_path / "Series").mkdir()
        nb = tmp_path / "Series" / "nb.ipynb"
        fenced = "Exemple :\n```lean\n-- voir [annexe](../Other/target.ipynb)\n```"
        f = scan_href(nb, [_md(fenced)], tmp_path)
        assert f == []

    def test_real_link_beside_codespan_still_fires(self, tmp_path):
        (tmp_path / "Series").mkdir()
        nb = tmp_path / "Series" / "nb.ipynb"
        cells = [_md("Formule `[]((p => q))` et lien casse [annexe](../Other/target.ipynb).")]
        f = scan_href(nb, cells, tmp_path)
        assert _cats(f) == {"HREF_MISSING"} and f[0]["evidence"] == "../Other/target.ipynb"

    def test_existing_relative_href_is_silent(self, tmp_path):
        (tmp_path / "Series").mkdir()
        (tmp_path / "Other").mkdir()
        (tmp_path / "Other" / "target.ipynb").write_text("{}", encoding="utf-8")
        nb = tmp_path / "Series" / "nb.ipynb"
        cells = [_md("Voir [l'annexe](../Other/target.ipynb) pour la suite.")]
        assert scan_href(nb, cells, tmp_path) == []

    def test_http_and_anchor_links_skipped(self, tmp_path):
        (tmp_path / "Series").mkdir()
        nb = tmp_path / "Series" / "nb.ipynb"
        cells = [_md("[site](https://example.com/x.ipynb) et [section](#ancre)")]
        assert scan_href(nb, cells, tmp_path) == []


# ---------------------------------------------------------------------------
# Class (h): solution leaks
# ---------------------------------------------------------------------------

LEAN_TODO = (
    "theorem exo1_self_zero :\n"
    "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
    "  -- TODO etudiant\n"
    "  sorry"
)

class TestSolutionLeak:
    def test_worked_proof_before_todo_fires(self):
        cells = [
            _md("### Exercice 1\nProuvez le théorème.\n"
                "```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code(LEAN_TODO),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"
        assert "trueError_self" in f[0]["message"] or "exo1_self_zero" in f[0]["message"]

    def test_skeleton_fence_with_sorry_is_silent(self):
        cells = [
            _md("### Exercice 1\nLe squelette :\n"
                "```lean\ntheorem exo1_self_zero :\n"
                "  -- TODO etudiant\n  sorry\n```"),
            _code(LEAN_TODO),
        ]
        assert scan_solution_leak(cells) == []

    def test_given_data_fence_is_silent(self):
        # Scaffolding: the md shows the data the exercise works on (#CSP-4).
        cells = [
            _md("Les donnees :\n```csharp\njobs_data = [\n    (1, 4, 20),\n]\n```"),
            _code("var model = build(jobs_data); // TODO etudiant\n"),
        ]
        assert scan_solution_leak(cells) == []

    def test_cell_counting_lean_sorry_is_not_an_exercise(self):
        """#34727: a cell that COUNTS the `sorry` occurrences of a Lean file
        is not a student exercise -- the `sorry`s live in string literals and
        in comments. The Lean excerpt in front of it is the quotation of the
        formalisation (the modules it names), not a leaked solution.
        The cells are the ones of the KNOTS-01 C# twin, trimmed."""
        cells = [
            _md("## 4.1 Preuve de Piccirillo (2020) -- Le formalisme Lean\n"
                "La chaine logique, module par module :\n"
                "```lean\n"
                "/-! ## 1. Mutation de Conway -- `Mutation.lean` -/\n"
                "structure ConwaySphere where\n  points : Fin 4 -> Nat\n"
                "def AreMutants (k1 k2 : Knot) : Prop :=\n"
                "  exists (d1 d2 : KnotDiagram), ...\n"
                "/-! ## 2. Codes PD -- `ConwayPD.lean` -/\n"
                "/-! ## 3. Polynome d'Alexander trivial -- `AlexanderTrivial.lean` -/\n"
                "theorem conway_trivial_alexander : delta(conway) = 1\n"
                "```\n"
                "La cellule suivante lit `knot_lean/Knots/Conway.lean`."),
            _code("using System.IO;\n"
                  "// Extrait structure d'un fichier Lean : compte naive de 'sorry'.\n"
                  "static class LeanExtract\n{\n"
                  "    public static (int decls, int sorry) Extraire(string chemin)\n"
                  "    {\n"
                  "        string src = File.ReadAllText(chemin, Encoding.UTF8);\n"
                  "        if (src.Contains(\"sorry\")) { }\n"
                  "        return (0, CountOccurrences(src, \"sorry\"));\n"
                  "    }\n"
                  "}\n"
                  "string conwayPath = \"knot_lean/Knots/Conway.lean\";\n"
                  "Console.WriteLine(\"Le contenu a migre dans Mutation.lean, "
                  "ConwayPD.lean et AlexanderTrivial.lean.\");\n"),
        ]
        assert scan_solution_leak(cells) == []

    def test_lean_sorry_placeholder_still_fires(self):
        """The positive witness: a `sorry` PLACEHOLDER in code position still
        marks the cell as an exercise, so the proof in front of it is still
        a leak."""
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code("theorem exo1_self_zero :\n"
                  "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                  "  sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_sorry_after_a_csharp_multiline_string_is_still_seen(self):
        """A `sorry` inside a C# verbatim multi-line string (`\"\"\"…\"\"\"`)
        is a mention; the removal of the literal must not swallow the REAL
        placeholder that follows its closing -- the cell stays an exercise."""
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code('string exemple = """\ntheorem cite : ... := by sorry\n""";\n'
                  "theorem exo1_self_zero :\n"
                  "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                  "  sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_sorry_only_inside_a_lean_block_comment_is_not_an_exercise(self):
        """A `sorry` inside a Lean block comment (`/- … -/`) is a mention: the
        cell is not an exercise, and the Lean excerpt in front of it is not
        read as a leaked solution."""
        cells = [
            _md("### 4.1 Le formalisme Lean\n```lean\n"
                "def AreMutants (k1 k2 : Knot) : Prop :=\n"
                "  exists (d1 d2 : KnotDiagram), ...\n"
                "theorem conway_trivial_alexander : delta(conway) = 1\n```"),
            _code("/- une mention : sorry dans un commentaire de bloc -/\n"
                  "int x = 1;\n"),
        ]
        assert scan_solution_leak(cells) == []

    def test_sorry_theorem_inside_a_python_string_is_not_an_exercise(self):
        """#34727, forme Lean-07 : un théorème à `sorry` dans une chaîne
        Python est une DONNEE de prompt (le template qu'on envoie au LLM),
        pas un placeholder d'exercice. La cellule n'est donc pas un
        exercice, et les exemples few-shot qui la précèdent ne sont pas
        une solution fuitee.

        Les cellules sont celles de Lean-07 (cellules 27 et 28), recopiées."""
        cells = [
            _md("#### 3. Few-shot learning : Exemples similaires\n\n"
                "```\n"
                "Exemple 1:\n"
                "theorem add_comm (a b : Nat) : a + b = b + a := by\n"
                "  exact Nat.add_comm a b\n\n"
                "Exemple 2:\n"
                "theorem mul_comm (a b : Nat) : a * b = b * a := by\n"
                "  exact Nat.mul_comm a b\n"
                "```\n"),
            _code('theorem = "theorem add_comm_example (a b : Nat) : a + b = b + a := by sorry"\n'
                  "prompt = LeanProofPrompt.build_initial_prompt(theorem)\n"
                  "print(prompt[:300] + \"...\")\n"
                  "llm_response = \"\"\"Voici la preuve:\n"
                  "```lean\n"
                  "theorem add_comm_example (a b : Nat) : a + b = b + a := by\n"
                  "  exact Nat.add_comm a b\n"
                  "```\n"
                  "\"\"\"\n"
                  "extracted = LeanProofPrompt.extract_lean_code(llm_response)\n"
                  "print(f\"Code extrait: {extracted}\")\n"),
        ]
        assert scan_solution_leak(cells) == []

    def test_sorry_placeholder_after_a_python_string_is_still_seen(self):
        """Le jumeau positif : le même couple (exemple few-shot, cellule de
        code), mais le `sorry` est en position de code Lean -- la cellule
        reste un exercice, l'exemple qui la précède reste une fuite."""
        cells = [
            _md("#### 3. Few-shot learning : Exemples similaires\n\n"
                "```\n"
                "Exemple 1:\n"
                "theorem add_comm (a b : Nat) : a + b = b + a := by\n"
                "  exact Nat.add_comm a b\n"
                "```\n"),
            _code('theorem = "theorem add_comm_example (a b : Nat) : a + b = b + a := by sorry"\n'
                  "prompt = LeanProofPrompt.build_initial_prompt(theorem)\n"
                  "print(prompt[:300] + \"...\")\n"
                  "llm_response = \"\"\"Voici la preuve:\n"
                  "```lean\n"
                  "theorem add_comm_example (a b : Nat) : a + b = b + a := by\n"
                  "  exact Nat.add_comm a b\n"
                  "```\n"
                  "\"\"\"\n"
                  "extracted = LeanProofPrompt.extract_lean_code(llm_response)\n"
                  "print(f\"Code extrait: {extracted}\")\n"
                  "theorem add_comm_example (a b : Nat) : a + b = b + a := by\n"
                  "  sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_sorry_after_a_lean_block_comment_is_still_seen(self):
        """The counterpart: a real placeholder AFTER the closing of a Lean
        block comment still marks the cell as an exercise."""
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code("/- une mention : sorry dans un commentaire de bloc -/\n"
                  "theorem exo1_self_zero :\n"
                  "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                  "  sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_sorry_inside_a_nested_lean_block_comment_is_not_an_exercise(self):
        """#34815, remontée de revue sur #34870 : le commentaire de bloc Lean
        s'imbrique. Un `sorry` à l'intérieur du bloc interne appartient au
        commentaire, pas au code : la cellule n'est pas un exercice, l'extrait
        Lean qui la précède n'est pas une solution fuitée.

        Avec `src.find("-/", i + 2)`, la fermeture interne fermait le bloc
        externe et le `sorry` ressortait en code : faux positif de la classe
        (h), la seule de sévérité HIGH du module."""
        cells = [
            _md("### 4.1 Preuve de Piccirillo (2020) -- Le formalisme Lean\n"
                "La chaine logique, module par module :\n"
                "```lean\n"
                "def AreMutants (k1 k2 : Knot) : Prop :=\n"
                "  exists (d1 d2 : KnotDiagram), ...\n"
                "theorem conway_trivial_alexander : delta(conway) = 1\n"
                "```\n"
                "La cellule suivante lit `knot_lean/Knots/Conway.lean`."),
            _code("/- note : AreMutants et conway_trivial_alexander\n"
                  "   /- mention -/\n"
                  "sorry\n"
                  "   -/\n"
                  "def AreMutants (k1 k2 : Knot) : Prop := by\n"
                  "  exact AreMutants_refl k1 k2\n"),
        ]
        assert scan_solution_leak(cells) == []

    def test_sorry_after_a_nested_lean_block_comment_is_still_seen(self):
        """Le jumeau positif : le `sorry` est APRÈS la fermeture du bloc
        externe, donc en position de code -- la cellule reste un exercice et
        l'extrait qui la précède reste une fuite."""
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code("/- note /- mention : sorry -/ fin -/\n"
                  "theorem exo1_self_zero :\n"
                  "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                  "  sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_unclosed_nested_lean_block_comment_keeps_the_sorry_visible(self):
        """Le bloc externe reste ouvert à la fin de la source : une source
        malformée ne doit pas cacher un `sorry` réel, comme pour un bloc non
        imbriqué non fermé."""
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero :\n"
                "    PacLearning.trueError Dcoin (fun _ => true) (fun _ => true) = 0 := by\n"
                "  exact PacLearning.trueError_self Dcoin (fun _ => true)\n```"),
            _code("/- note /- mention -/ theorem exo1_self_zero : True := by sorry\n"),
        ]
        f = scan_solution_leak(cells)
        assert _cats(f) == {"SOLUTION_LEAK"} and f[0]["severity"] == "HIGH"

    def test_python_raw_string_with_escaped_quote_does_not_hide_solution_leak(self):
        src = r'''pattern = r"\""
s = "x"
exo1_self_zero = None
theorem = exo1_self_zero
sorry
'''
        compile(src, "<raw-string-scan-counterexample>", "exec")
        cells = [
            _md("### Exercice 1\n```lean\ntheorem exo1_self_zero : True := by\n"
                "  exact True.intro\n```"),
            _code(src),
        ]
        findings = scan_solution_leak(cells)
        assert _cats(findings) == {"SOLUTION_LEAK"}
        assert findings[0]["severity"] == "HIGH"


# ---------------------------------------------------------------------------
# Class (d): arithmetic
# ---------------------------------------------------------------------------

class TestArithmetic:
    def test_false_multiplication_fires(self):
        f = scan_arithmetic([_md("On obtient 30 × 4 = 150 runs au total.")])
        assert _cats(f) == {"ARITH_WRONG"} and f[0]["severity"] == "HIGH"

    def test_true_multiplication_is_silent(self):
        assert scan_arithmetic([_md("30 compositions × 5 graines = 150 runs.")]) == []

    def test_tail_of_longer_sum_is_silent(self):
        # "2 x 7 x 3 = 42" -- the tail "7 x 3 = 42" must not fire.
        assert scan_arithmetic([_md("(2 × 7 × 3 = 42)")]) == []
        assert scan_arithmetic([_md("20×5 + 25×3 + 40×2 = 375cm")]) == []

    def test_power_result_is_silent(self):
        # "65536 x 65536 = 2^32": the regex stops at the base "2" (#27254).
        assert scan_arithmetic([_md("65536 × 65536 = 2^32 combinaisons.")]) == []
        assert scan_arithmetic([_md("65536 * 65536 = 2**32")]) == []
        assert scan_arithmetic([_md("1000 × 1000000 = 1e9 opérations")]) == []
        assert scan_arithmetic([_md("1000 × 4300000 = 4,3 × 10^9")]) == []
        # an operand written as a power is the tail of a longer expression
        assert scan_arithmetic([_md("2^16 × 2^16 = 2^32")]) == []

    def test_false_product_before_prose_still_fires(self):
        # the exponent guard must not swallow a plain wrong product
        f = scan_arithmetic([_md("On a 12 × 12 = 124 cases, et 2^8 au total.")])
        assert _cats(f) == {"ARITH_WRONG"}


# ---------------------------------------------------------------------------
# Class (g): phantoms
# ---------------------------------------------------------------------------

class TestPhantom:
    def test_phantom_entity_fires(self):
        # #14166: the md shows `Race` as a combinator; the code defines Switch.
        cells = [
            _md("Le generateur :\n```python\ncombinator = rng.choice([\"Seq\", \"Parallel\", \"Race\"])\nresult = Race(op1, op2)\n```"),
            _md("Autre exemple :\n```python\nchosen = Race(x, y)\n```"),
            _code("class Switch:\n    pass\nrng.choice([\"Seq\", \"Switch\"])",
                  [_out_text("4 combinateurs : Seq, Switch, Repeat, Parallel")]),
        ]
        f = scan_phantom(cells)
        assert "PHANTOM_IN_FENCE" in _cats(f)
        assert any("Race" in x["message"] for x in f)

    def test_real_entity_is_silent(self):
        cells = [
            _md("Le combinateur :\n```python\ncombinator = Switch(op1, op2)\nchoisi = Switch(a, b)\n```"),
            _code("class Switch:\n    pass"),
        ]
        assert scan_phantom(cells) == []

    def test_french_trailing_comments_are_silent(self):
        # Lean fences carry French trailing comments (#14161) whose words are
        # not entities.
        cells = [
            _md("```lean\nweight := fun _ => 1 / 2    -- chaque poids vaut 1/2\n"
                "sum_one := by simp              -- la somme des poids vaut 1\n```"),
            _md("```lean\nautre := poids (x) -- la somme des poids vaut 1\n```"),
            _code("def weight := 1 / 2"),
        ]
        assert scan_phantom(cells) == []

    def test_prose_line_in_fence_is_silent(self):
        # Simulated output lines are not code (#14164).
        cells = [
            _md("Sortie :\n```\nPlanning realisable avec B : duree = 4.5h\n```\n"
                "Autre :\n```\nPlanning realisable sans B : duree = 4.0h\n```\n"),
            _code("var planning = Solve();"),
        ]
        assert scan_phantom(cells) == []

    def test_base64_image_not_counted_as_existence(self):
        # A bare `Race` inside an image/png payload is coincidence.
        png = {"output_type": "display_data", "data": {"image/png": "aEVJRaceU5N"}}
        cells = [
            _md("```python\ncombinateur = Race(a, b)\n```"),
            _md("```python\nchoix = Race(c, d)\n```"),
            _code("class Switch:\n    pass", [png]),
        ]
        assert "PHANTOM_IN_FENCE" in _cats(scan_phantom(cells))


# ---------------------------------------------------------------------------
# Class (a): ungrounded numbers
# ---------------------------------------------------------------------------

class TestNumbers:
    def test_fabricated_decimal_fires_low(self):
        cells = [
            _md("La mediane atteint 0.9953 selon code[0]."),
            _code("print(0.9950)", [_out_text("0.9950")]),
        ]
        f = scan_numbers(cells)
        assert _cats(f) == {"UNGROUNDED_NUMBER"} and f[0]["severity"] == "LOW"

    def test_grounded_decimal_is_silent(self):
        cells = [
            _md("La mediane atteint 0.9953 selon code[0]."),
            _code("print(0.9953)", [_out_text("0.9953")]),
        ]
        assert scan_numbers(cells) == []

    def test_short_bounds_are_silent(self):
        cells = [_md("Avec delta = 0.05 et code[0]."), _code("pass")]
        assert scan_numbers(cells) == []


# ---------------------------------------------------------------------------
# CI wrapper: regression semantics
# ---------------------------------------------------------------------------

def _nb_file(path: Path, cells: list[dict]) -> Path:
    path.write_text(json.dumps({"cells": cells, "metadata": {}, "nbformat": 4}), encoding="utf-8")
    return path


class TestCiGate:
    def test_new_high_finding_is_a_regression(self, tmp_path):
        base = _nb_file(tmp_path / "base.ipynb",
                        [_md("# Titre"), _code("1+1"), _md("interp")])
        head = _nb_file(tmp_path / "head.ipynb",
                        [_md("# Titre"), _code("1+1"), _md("interp de code[9]")])
        new = enrich_quality_ci.regressions(str(base), str(head), tmp_path)
        assert any(c == "ANCHOR_OOR" for c, _ in new)
        assert enrich_quality_ci.main(["--base", str(base), "--head", str(head),
                                       "--repo-root", str(tmp_path)]) == 1

    def test_pre_existing_finding_does_not_block(self, tmp_path):
        bad_md = "interp de code[9]"
        base = _nb_file(tmp_path / "base.ipynb",
                        [_md("# Titre"), _code("1+1"), _md(bad_md)])
        head = _nb_file(tmp_path / "head.ipynb",
                        [_md("# Titre"), _code("1+1"), _md(bad_md),
                         _md("Ajout inoffensif sans defaut.")])
        assert enrich_quality_ci.regressions(str(base), str(head), tmp_path) == []
        assert enrich_quality_ci.main(["--base", str(base), "--head", str(head),
                                       "--repo-root", str(tmp_path)]) == 0

    def test_no_base_every_high_counts(self, tmp_path):
        head = _nb_file(tmp_path / "head.ipynb",
                        [_md("# Titre"), _code("1+1"), _md("interp de code[9]")])
        assert enrich_quality_ci.main(["--base", "NONE", "--head", str(head),
                                       "--repo-root", str(tmp_path)]) == 1

    def test_resolve_base_accepts_none_literal(self, tmp_path):
        """Issue #17424: --base NONE means brand-new notebook, no baseline."""
        from enrich_quality_ci import resolve_base, BaseNotResolvedError
        assert resolve_base(None, "/some/head.ipynb", tmp_path) is None
        assert resolve_base("", "/some/head.ipynb", tmp_path) == ""
        assert resolve_base("NONE", "/some/head.ipynb", tmp_path) == "NONE"

    def test_resolve_base_accepts_existing_path(self, tmp_path):
        """Issue #17424: an extracted file path passes through unchanged."""
        from enrich_quality_ci import resolve_base
        real = tmp_path / "base.ipynb"
        real.write_text("{}")
        assert resolve_base(str(real), "/some/head.ipynb", tmp_path) == str(real)

    def test_resolve_base_rejects_git_rev(self, tmp_path):
        """Issue #17424: --base HEAD / --base HEAD~1 / etc. must fail loudly.

        Previously these silently rendered an empty base, fabricating
        new-REGRESSION verdicts for findings that pre-existed in base.
        """
        from enrich_quality_ci import resolve_base, BaseNotResolvedError
        head = _nb_file(tmp_path / "head.ipynb",
                        [_md("# Titre"), _code("1+1"), _md("interp de code[9]")])
        with pytest.raises(BaseNotResolvedError) as excinfo:
            resolve_base("HEAD", str(head), tmp_path)
        assert "HEAD" in str(excinfo.value)
        assert "17424" in str(excinfo.value)
        with pytest.raises(BaseNotResolvedError):
            resolve_base("HEAD~1", str(head), tmp_path)
        with pytest.raises(BaseNotResolvedError):
            resolve_base("origin/main", str(head), tmp_path)

    def test_main_fails_loudly_on_unresolved_base(self, tmp_path, capsys):
        """Issue #17424: rc=2 distinct from REGRESSION=1 so CI can branch."""
        head = _nb_file(tmp_path / "head.ipynb",
                        [_md("# Titre"), _code("1+1"), _md("interp de code[9]")])
        rc = enrich_quality_ci.main(["--base", "HEAD", "--head", str(head),
                                     "--repo-root", str(tmp_path)])
        assert rc == 2
        err = capsys.readouterr().err
        assert "HEAD" in err
        assert "17424" in err
