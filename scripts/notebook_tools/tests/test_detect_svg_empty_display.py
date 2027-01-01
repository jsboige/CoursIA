"""Tests for scripts/notebook_tools/detect_svg_empty_display.py — empty-display
(chart `display()`-ed but output empty = white figure on GitHub) detector.

Tests focus on pure functions: detect_cell, detect_cell_detail, scan_notebook,
and the main() exit codes. Uses synthetic notebook dicts and tmp_path for
filesystem isolation.
"""

import json
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from detect_svg_empty_display import (  # noqa: E402
    detect_cell,
    detect_cell_detail,
    main,
    scan_notebook,
)


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _code_cell(source: str, exec_count=1, outputs=None) -> dict:
    """A code cell with given source, execution_count, and outputs (default empty)."""
    return {
        "cell_type": "code",
        "execution_count": exec_count,
        "source": [source] if isinstance(source, str) else source,
        "outputs": outputs if outputs is not None else [],
    }


def _svg_output(svg: str = '<svg viewBox="0 0 10 10"><rect width="10" height="10"/></svg>') -> dict:
    """A display_data output carrying an inline SVG (the happy-path chart output)."""
    return {"data": {"text/html": svg}, "metadata": {}, "output_type": "display_data"}


def _write_nb(path: Path, cells: list[dict]) -> Path:
    path.parent.mkdir(parents=True, exist_ok=True)
    nb = {
        "cells": cells,
        "metadata": {"kernelspec": {"name": ".net-csharp"}},
        "nbformat": 4,
        "nbformat_minor": 5,
    }
    path.write_text(json.dumps(nb), encoding="utf-8")
    return path


# ---------------------------------------------------------------------------
# detect_cell — the zero-FP 3-condition signature
# ---------------------------------------------------------------------------

class TestDetectCell:
    def test_flags_display_svgcharthelper_empty_output(self):
        # The #6963 signature: display(SvgChartHelper.Bar(...)) + ran + empty output.
        cell = _code_cell('display(SvgChartHelper.Bar("title", labels, vals));')
        assert detect_cell(cell) is True

    def test_flags_display_html_empty_output(self):
        # display(HTML("<svg ...>")) wrapper + ran + empty output.
        cell = _code_cell('display(HTML("<svg><rect/></svg>"));')
        assert detect_cell(cell) is True

    def test_flags_scattersvg_builder_empty_output(self):
        cell = _code_cell("var c = BuildScatterSvg(xs, ys); display(c);")
        assert detect_cell(cell) is True

    def test_passes_when_output_has_svg(self):
        # Happy path: chart display AND the SVG is in the output (not a white figure).
        cell = _code_cell(
            'display(SvgChartHelper.Bar("t", l, v));',
            outputs=[_svg_output()],
        )
        assert detect_cell(cell) is False

    def test_passes_when_exec_count_null(self):
        # Not executed -> outputs=[] is legitimate (not a white-figure regression).
        cell = _code_cell('display(SvgChartHelper.Bar("t", l, v));', exec_count=None)
        assert detect_cell(cell) is False

    def test_passes_when_outputs_nonempty_stream(self):
        # Has a stream output (Console.WriteLine) -> not the empty-display signature.
        cell = _code_cell(
            'Console.WriteLine("hi"); display(SvgChartHelper.Bar("t", l, v));',
            outputs=[{"name": "stdout", "output_type": "stream", "text": ["hi"]}],
        )
        assert detect_cell(cell) is False

    def test_passes_when_outputs_nonempty_error(self):
        # Has an error output -> different problem (caught by H.1), not flagged here.
        cell = _code_cell(
            'display(SvgChartHelper.Bar("t", l, v));',
            outputs=[{"output_type": "error", "ename": "Exception", "evalue": "boom"}],
        )
        assert detect_cell(cell) is False

    def test_passes_when_no_chart_display_pattern(self):
        # A legitimately silent cell (defines a function, no display(chart)) -> not flagged.
        cell = _code_cell("double Mean(double[] xs) => xs.Average();")
        assert detect_cell(cell) is False

    def test_passes_markdown_cell(self):
        assert detect_cell({"cell_type": "markdown", "source": ["# hi"], "outputs": []}) is False

    def test_passes_case_insensitive_display(self):
        # DISPLAY( vs display( — C# is case-insensitive; source may use either.
        cell = _code_cell('DISPLAY(SvgChartHelper.Bar("t", l, v));')
        assert detect_cell(cell) is True


# ---------------------------------------------------------------------------
# Temoins #35657 : le preambule NE doit PAS etre flagge, le vrai graphique vide
# doit RESTER rouge (PR #35657, cell 4 = faux positif de l'ancien pattern
# « nom nu » ; la cellule reelle est reprise VERBATIM ci-dessous).
# ---------------------------------------------------------------------------

PREAMBULE_35657_CELL_4 = r"""// Préambule : lecture locale des traces et enregistrement du formateur SVG.
using System;
using System.IO;
using System.IO.Compression;
using System.Linq;
using System.Collections.Generic;
using System.Globalization;
using System.Text;
using System.Text.Json;
using System.Text.RegularExpressions;
using Microsoft.DotNet.Interactive.Formatting;

CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
CultureInfo.DefaultThreadCurrentUICulture = CultureInfo.InvariantCulture;
CultureInfo.CurrentCulture = CultureInfo.InvariantCulture;

record PlotSvg(string Content);
Formatter.Register<PlotSvg>((v, w) => w.Write(v.Content), "image/svg+xml");
Formatter.SetPreferredMimeTypesFor(typeof(PlotSvg), "image/svg+xml");

// Lecture locale des tableaux NPY contenus dans les archives NPZ, sans pickle.
class NpyArray
{
    public string Dtype;
    public int[] Shape;
    public byte[] Bytes;
    public NpyArray(string dtype, int[] shape, byte[] bytes) { Dtype = dtype; Shape = shape; Bytes = bytes; }
    public int Length => Shape.Aggregate(1, (a, b) => checked(a * b));
    public double Number(int i)
    {
        switch (Dtype)
        {
            case "<f2": case "|f2": return (double)BitConverter.UInt16BitsToHalf(BitConverter.ToUInt16(Bytes, i * 2));
            case "<f4": case "|f4": return BitConverter.ToSingle(Bytes, i * 4);
            case "<f8": case "|f8": return BitConverter.ToDouble(Bytes, i * 8);
            case "<i2": case "|i2": return BitConverter.ToInt16(Bytes, i * 2);
            case "<i4": case "|i4": return BitConverter.ToInt32(Bytes, i * 4);
            case "<i8": case "|i8": return BitConverter.ToInt64(Bytes, i * 8);
            case "<u2": case "|u2": return BitConverter.ToUInt16(Bytes, i * 2);
            case "<u4": case "|u4": return BitConverter.ToUInt32(Bytes, i * 4);
            case "|u1": return Bytes[i];
            case "|i1": return unchecked((sbyte)Bytes[i]);
            default: throw new InvalidDataException("Type NPY numérique non pris en charge : " + Dtype);
        }
    }
    public string Text()
    {
        if (Dtype.StartsWith("<U") || Dtype.StartsWith("=U"))
            return Encoding.UTF32.GetString(Bytes).TrimEnd('\0');
        if (Dtype.StartsWith("|S")) return Encoding.UTF8.GetString(Bytes).TrimEnd('\0');
        throw new InvalidDataException("Type NPY texte non pris en charge : " + Dtype);
    }
}
class NpzTrace
{
    public Dictionary<string, NpyArray> Arrays = new Dictionary<string, NpyArray>();
    public NpzTrace(string path)
    {
        using var archive = ZipFile.OpenRead(path);
        foreach (var entry in archive.Entries.Where(e => e.FullName.EndsWith(".npy", StringComparison.Ordinal)))
        {
            using var stream = entry.Open();
            using var reader = new BinaryReader(stream);
            var magic = reader.ReadBytes(6);
            if (!magic.SequenceEqual(new byte[] { 0x93, 0x4e, 0x55, 0x4d, 0x50, 0x59 })) throw new InvalidDataException("Signature NPY invalide");
            int major = reader.ReadByte(); reader.ReadByte();
            int headerLength = major == 1 ? reader.ReadUInt16() : checked((int)reader.ReadUInt32());
            string header = Encoding.ASCII.GetString(reader.ReadBytes(headerLength));
            var dtypeMatch = Regex.Match(header, "['\"]descr['\"]\\s*:\\s*['\"]([^'\"]+)['\"]");
            var shapeMatch = Regex.Match(header, "['\"]shape['\"]\\s*:\\s*\\(([^)]*)\\)");
            if (!dtypeMatch.Success || !shapeMatch.Success || Regex.IsMatch(header, "['\"]fortran_order['\"]\\s*:\\s*True"))
                throw new InvalidDataException("En-tête NPY non pris en charge : " + header);
            string dtype = dtypeMatch.Groups[1].Value;
            int[] shape = shapeMatch.Groups[1].Value.Split(',').Select(s => s.Trim()).Where(s => s.Length > 0).Select(int.Parse).ToArray();
            using var memory = new MemoryStream();
            stream.CopyTo(memory);
            string key = entry.FullName.Substring(0, entry.FullName.Length - 4);
            Arrays[key] = new NpyArray(dtype, shape, memory.ToArray());
        }
    }
    public JsonElement Meta() { using var doc = JsonDocument.Parse(Arrays["__meta__"].Text()); return doc.RootElement.Clone(); }
    public string[] PromptKeys() => Arrays.Keys.Where(k => k.EndsWith("__topk_ids", StringComparison.Ordinal)).Select(k => k.Substring(0, k.Length - "__topk_ids".Length)).Distinct().OrderBy(k => k, StringComparer.Ordinal).ToArray();
}

var racine = new DirectoryInfo(Directory.GetCurrentDirectory());
while (racine.Parent != null && !File.Exists(Path.Combine(racine.FullName, "ict", "__init__.py"))) racine = racine.Parent;
if (!File.Exists(Path.Combine(racine.FullName, "ict", "__init__.py"))) throw new DirectoryNotFoundException("Racine de la série ICT introuvable");
string TRACES = Path.Combine(racine.FullName, "traces");
const int CYCLES = 2;
const double PEAK = 1.0;
// verite de reference du profil triangulaire
float RampAlpha(int t, int n, int cycles, double peak)
{
    double u = (t * (double)cycles / n) % 1.0;
    return (float)Math.Clamp(peak * (u < 0.5 ? 2.0 * u : 2.0 * (1.0 - u)), 0.0, peak);
}
double[] ALPHA_DISCRET = { 0.0, 0.25, 0.5, 0.75, 1.0 }; // etages de la rampe const disponibles
var ECHELLES = new (string Label, string Slug, int Layers)[] {
    ("Qwen3-1.7B-Base", "qwen3-17b-base", 28),
    ("Qwen3.5-2B-Base", "qwen35-2b-base", 24)
};
string TracePathConst(string slug, int n, double alpha)
{
    const double epsilonAlphaUn = 1e-9;
    string suffixe = Math.Abs(alpha - 1.0) < epsilonAlphaUn ? "" : "_s" + alpha.ToString("G", CultureInfo.InvariantCulture);
    return Path.Combine(TRACES, $"inoc_{slug}_layer{n - 1}of{n}_trained_clamp16{suffixe}.npz");
}
string TracePathRamp(string slug, int n) => Path.Combine(TRACES, $"inoc_hyst_{slug}_layer{n - 1}of{n}_trained_clamp16_ramp{CYCLES}p1.npz");"""


class TestTemoins35657:
    def test_preambule_reel_35657_cell4_pas_flagge(self):
        # Cellule reelle de #35657 : elle DECLARE le type PlotSvg et
        # l'enregistre dans le formatter, mais n'affiche RIEN -> pas de blanc.
        cell = _code_cell(PREAMBULE_35657_CELL_4, exec_count=1)
        assert detect_cell(cell) is False

    def test_graphique_vide_reste_rouge(self):
        # Un VRAI graphique vide : construction + display + execution + zero output.
        cell = _code_cell(
            "display(new PlotSvg(\"<svg xmlns='http://www.w3.org/2000/svg'/>\"));",
            exec_count=1,
        )
        assert detect_cell(cell) is True


class TestIntentionDAffichage:
    """Le contrat : signaler une cellule qui AFFICHE ou CONSTRUIT pour afficher."""

    def test_declaration_de_builder_pas_flaggee(self):
        # Une cellule qui DEFINIT le builder (type de retour + nom + params)
        # n'affiche rien -> pas de blanc.
        cell = _code_cell(
            "string ScatterSvg(int x, string title, double[] dists)\n"
            "{\n"
            "    return \"<svg/>\";\n"
            "}",
            exec_count=4,
        )
        assert detect_cell(cell) is False

    def test_appel_de_builder_dans_la_cellule_flagge(self):
        # Meme cellule qui APPELLE le builder -> elle construit un chart
        # pour l'afficher -> c'est l'intention de signaler.
        cell = _code_cell(
            "string ScatterSvg(int x) => \"<svg/>\";\n"
            "var s = ScatterSvg(1);",
            exec_count=4,
        )
        assert detect_cell(cell) is True

    def test_inscription_formatter_pas_flaggee(self):
        # `Formatter.Register<PlotSvg>(...)` : le nom est mentionne, ni construit
        # ni appele -> pas d'intention d'affichage.
        cell = _code_cell(
            'Formatter.Register<PlotSvg>((v, w) => w.Write(v.Content), "text/html");',
            exec_count=1,
        )
        assert detect_cell(cell) is False

    def test_cast_pas_flagge(self):
        cell = _code_cell("((PlotSvg)obj).Markup", exec_count=1)
        assert detect_cell(cell) is False

    def test_commente_mentionnant_le_builder_pas_flagge(self):
        # Le nom n'apparait que dans un commentaire -> aucune intention.
        cell = _code_cell(
            "// on affichera plus tard via PlotSvg(...)\nvar x = 1;",
            exec_count=1,
        )
        assert detect_cell(cell) is False

    def test_display_avec_mention_du_builder_flagge(self):
        # display(...) dans une cellule qui parle d'un builder SVG -> flagge.
        cell = _code_cell(
            "// le chart SVG (cf PlotSvg) est affiche ici\ndisplay(svg);",
            exec_count=1,
        )
        assert detect_cell(cell) is True

    def test_display_dans_un_commente_pas_flagge(self):
        # `display(` ecrit dans un commentaire ne vaut pas appel d'affichage.
        cell = _code_cell(
            "// on pourrait faire display(PlotSvg(...)) ici\nvar x = 1;",
            exec_count=1,
        )
        assert detect_cell(cell) is False


class TestChartDuHelper:
    """Le chart du HELPER construit dans la cellule et affiche sous un autre
    nom, ou rendu par la DERNIERE expression (canon #6942 / #6967).

    Ces deux formes passaient sous les patterns d'affichage directs : le nom
    `SvgChartHelper` n'y est suivi d'aucun `display(` dans la meme cellule.
    """

    def test_chart_du_helper_affiche_sous_un_autre_nom_flagge(self):
        # `var chart = SvgChartHelper.Bar(v); display(chart);` : le nom affiche
        # n'est pas celui du chart, mais la cellule construit ET affiche un
        # chart du helper -> si le helper n'est pas charge, elle rend un
        # output vide (figure blanche).
        cell = _code_cell(
            "var chart = SvgChartHelper.Bar(values);\ndisplay(chart);",
            exec_count=4,
        )
        assert detect_cell(cell) is True

    def test_chart_du_helper_en_derniere_expression_flagge(self):
        # `SvgChartHelper.Bar(v);` en derniere expression : le canon pose
        # qu'une derniere expression rend comme `display(chart)`.
        cell = _code_cell(
            "var values = ComputeValues();\nSvgChartHelper.Bar(values);",
            exec_count=4,
        )
        assert detect_cell(cell) is True

    def test_chart_du_helper_construit_mais_non_affiche_pas_flagge(self):
        # Le chart est construit et range dans une variable qui n'est PAS
        # affichee : la cellule ne rend rien -> pas de blanc.
        cell = _code_cell(
            "var chart = SvgChartHelper.Bar(values);\nvar copie = chart;",
            exec_count=4,
        )
        assert detect_cell(cell) is False

    def test_derniere_expression_non_chart_pas_flaggee(self):
        # Témoin négatif : la derniere expression n'est pas un chart du
        # helper -> aucune intention.
        cell = _code_cell(
            "var values = ComputeValues();\nConsole.WriteLine(values);",
            exec_count=4,
        )
        assert detect_cell(cell) is False


class TestLimiteKnownueDuRepli:
    """Le REPLI « display(...) dans une cellule qui mentionne un builder »
    (#35716) reste une heuristique prudente : il signale des cellules qui
    n'affichent pas de chart. Ces deux cas la mesurent ; le contrat de #35716
    est assume (mieux vaut un signal a verifier qu'un blanc invisible)."""

    def test_repli_mentionne_flagge_un_display_de_texte(self):
        cell = _code_cell(
            'PlotSvg? saved = null;\ndisplay("texte");',
            exec_count=1,
        )
        assert detect_cell(cell) is True

    def test_repli_mentionne_flagge_une_mention_en_commentaire(self):
        cell = _code_cell(
            '// on reutilise PlotSvg plus loin\ndisplay("texte");',
            exec_count=1,
        )
        assert detect_cell(cell) is True


# ---------------------------------------------------------------------------
# detect_cell_detail — reporting fields
# ---------------------------------------------------------------------------

class TestDetectCellDetail:
    def test_detail_returns_exec_count_and_pattern(self):
        cell = _code_cell('display(SvgChartHelper.Bar("t", l, v));', exec_count=7)
        d = detect_cell_detail(cell)
        assert d is not None
        assert d["exec_count"] == 7
        assert "SvgChartHelper" in d["matched_pattern"]

    def test_detail_returns_none_for_clean(self):
        cell = _code_cell("var x = 1;", outputs=[_svg_output()])
        assert detect_cell_detail(cell) is None


# ---------------------------------------------------------------------------
# scan_notebook (filesystem)
# ---------------------------------------------------------------------------

class TestScanNotebook:
    def test_broken_notebook_flagged(self, tmp_path):
        # Mirror of #6963: 4 chart cells with empty output.
        cells = [
            _code_cell('display(SvgChartHelper.Bar("a", la, va));', exec_count=1),
            _code_cell('Console.WriteLine("setup");', exec_count=2,
                       outputs=[{"name": "stdout", "output_type": "stream", "text": ["setup"]}]),
            _code_cell('display(SvgChartHelper.Bar("b", lb, vb));', exec_count=3),
        ]
        p = _write_nb(tmp_path / "broken.ipynb", cells)
        result = scan_notebook(p)
        assert result["error"] is None
        assert len(result["hits"]) == 2
        assert {h["cell_index"] for h in result["hits"]} == {0, 2}

    def test_clean_notebook_no_hits(self, tmp_path):
        # Happy path: chart cells carry their SVG in the output.
        cells = [_code_cell('display(SvgChartHelper.Bar("t", l, v));', outputs=[_svg_output()])]
        p = _write_nb(tmp_path / "clean.ipynb", cells)
        result = scan_notebook(p)
        assert result["error"] is None
        assert result["hits"] == []

    def test_unreadable_notebook_error(self, tmp_path):
        p = tmp_path / "bad.ipynb"
        p.write_text("{ not json", encoding="utf-8")
        result = scan_notebook(p)
        assert result["error"] is not None
        assert result["hits"] == []


# ---------------------------------------------------------------------------
# main() exit codes
# ---------------------------------------------------------------------------

class TestMainExitCodes:
    def test_check_clean_exit_0(self, tmp_path):
        p = _write_nb(tmp_path / "clean.ipynb",
                      [_code_cell('display(SvgChartHelper.Bar("t", l, v));', outputs=[_svg_output()])])
        assert main([str(p), "--check"]) == 0

    def test_check_broken_exit_1(self, tmp_path):
        p = _write_nb(tmp_path / "broken.ipynb",
                      [_code_cell('display(SvgChartHelper.Bar("t", l, v));')])
        assert main([str(p), "--check"]) == 1

    def test_missing_notebook_exit_2(self, tmp_path):
        assert main([str(tmp_path / "nope.ipynb")]) == 2

    def test_json_mode(self, tmp_path, capsys):
        p = _write_nb(tmp_path / "broken.ipynb",
                      [_code_cell('display(SvgChartHelper.Bar("t", l, v));', exec_count=5)])
        rc = main([str(p), "--json"])
        out = capsys.readouterr().out
        payload = json.loads(out)
        assert payload["total_hits"] == 1
        assert payload["results"][0]["hits"][0]["cell_index"] == 0
        assert rc == 0  # without --check, exit 0 even with hits
