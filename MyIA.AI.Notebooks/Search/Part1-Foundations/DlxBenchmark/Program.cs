using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Linq;
using System.Text;
using DlxLib;

namespace DlxBenchmark
{
    /// <summary>
    /// Banc de mesure DlxLib : execute reellement la bibliotheque C# de
    /// couverture exacte (Algorithm X + Dancing Links) sur des instances
    /// transmises sur l'entree standard, et rend le cout d'encodage separe
    /// du cout de resolution.
    ///
    /// DlxLib (MIT, NuGet) ne publie qu'un assemblage .NET Framework 4.0, que
    /// le runtime .NET moderne sait aussi executer. Ce banc est compile en
    /// net48 sous Windows et en net10.0 ailleurs ; le pilote Python
    /// (run_comparison.py) l'appelle en sous-processus.
    ///
    /// Protocole d'entree (une instance par bloc) :
    ///   OPTIONS &lt;repeats&gt; &lt;warmup&gt; &lt;limit&gt;
    ///   INSTANCE &lt;id&gt; matrix &lt;nrows&gt; &lt;ncols&gt;  puis nrows lignes de ncols valeurs 0/1
    ///   INSTANCE &lt;id&gt; sudoku &lt;n&gt;                puis une ligne de n*n caracteres (0 = vide)
    ///
    /// Protocole de sortie :
    ///   META dlxlib_version &lt;version&gt;
    ///   META runtime &lt;description&gt;
    ///   META machine &lt;description&gt;
    ///   RESULT &lt;id&gt; &lt;nb_solutions&gt; &lt;plafonne 0|1&gt; &lt;encode_ms&gt; &lt;solve_ms&gt;
    ///   SOL &lt;id&gt; &lt;index canonique de chaque ligne, espace-separated&gt;
    ///
    /// Convention d'index canonique (identique au moteur Python du depot) :
    ///   - instance "matrix" : l'index de la ligne dans la matrice ;
    ///   - instance "sudoku" : (r * n + c) * n + (d - 1) pour le triplet
    ///     cellule (r, c) = valeur d.
    /// </summary>
    internal static class Program
    {
        private sealed class Instance
        {
            public string Id;
            public string Kind;
            public int Size;
            public int Rows;
            public int Cols;
            public string[] RawRows;   // instance "matrix" : lignes de valeurs 0/1
            public string Puzzle;       // instance "sudoku" : n*n caracteres
        }

        private static int Main(string[] args)
        {
            Console.OutputEncoding = new UTF8Encoding(false);
            var version = typeof(Dlx).Assembly.GetName().Version;
            Console.WriteLine("META dlxlib_version " + version);
            Console.WriteLine("META runtime " +
                System.Runtime.InteropServices.RuntimeEnvironment.GetSystemVersion() +
                " | framework " + Environment.Version + " | process " +
                System.Diagnostics.Process.GetCurrentProcess().ProcessName);
            Console.WriteLine("META machine " + Environment.OSVersion.Version +
                " | " + Environment.ProcessorCount + " cpu logiques" +
                " | " + System.Runtime.InteropServices.RuntimeInformation.ProcessArchitecture
                    .ToString().ToLowerInvariant());

            var repeats = 3;
            var warmup = 1;
            var limit = 0; // 0 = pas de plafond

            var instances = ReadInstances(Console.In, ref repeats, ref warmup, ref limit);
            foreach (var inst in instances)
            {
                RunInstance(inst, repeats, warmup, limit);
            }
            return 0;
        }

        private static List<Instance> ReadInstances(TextReader reader, ref int repeats, ref int warmup, ref int limit)
        {
            var list = new List<Instance>();
            string line;
            while ((line = reader.ReadLine()) != null)
            {
                line = line.Trim();
                if (line.Length == 0) continue;
                var parts = line.Split(new[] { ' ' }, StringSplitOptions.RemoveEmptyEntries);
                if (parts[0] == "OPTIONS")
                {
                    repeats = int.Parse(parts[1], CultureInfo.InvariantCulture);
                    warmup = int.Parse(parts[2], CultureInfo.InvariantCulture);
                    limit = int.Parse(parts[3], CultureInfo.InvariantCulture);
                    continue;
                }
                if (parts[0] != "INSTANCE") continue;

                var inst = new Instance { Id = parts[1], Kind = parts[2] };
                if (inst.Kind == "matrix")
                {
                    inst.Rows = int.Parse(parts[3], CultureInfo.InvariantCulture);
                    inst.Cols = int.Parse(parts[4], CultureInfo.InvariantCulture);
                    inst.RawRows = new string[inst.Rows];
                    for (int r = 0; r < inst.Rows; r++)
                    {
                        inst.RawRows[r] = (reader.ReadLine() ?? string.Empty).Trim();
                    }
                }
                else if (inst.Kind == "sudoku")
                {
                    inst.Size = int.Parse(parts[3], CultureInfo.InvariantCulture);
                    inst.Puzzle = (reader.ReadLine() ?? string.Empty).Trim();
                }
                list.Add(inst);
            }
            return list;
        }

        /// <summary>
        /// Encodage d'une instance en matrice 0/1 de couverture exacte.
        /// L'encodage est refait a chaque repetition et mesure : c'est le
        /// cout que l'on veut isoler de la resolution.
        ///
        /// Instance "matrix" : les lignes brutes sont converties en bool[,].
        /// Instance "sudoku" : 4*n^2 colonnes (cellule, ligne-valeur,
        /// colonne-valeur, bloc-valeur) et une ligne candidate par triplet
        /// cellule/valeur ; les triplets incompatibles avec les indices
        /// donnes sont retires. L'index canonique d'une ligne est
        /// (r * n + c) * n + (d - 1).
        /// </summary>
        private static void Encode(Instance inst, out bool[,] matrix, out int[] rowToCanonical)
        {
            if (inst.Kind == "matrix")
            {
                matrix = new bool[inst.Rows, inst.Cols];
                for (int r = 0; r < inst.Rows; r++)
                {
                    var values = inst.RawRows[r].Split(new[] { ' ' }, StringSplitOptions.RemoveEmptyEntries);
                    for (int c = 0; c < inst.Cols; c++)
                    {
                        matrix[r, c] = values[c] == "1";
                    }
                }
                rowToCanonical = new int[inst.Rows];
                for (int r = 0; r < inst.Rows; r++) rowToCanonical[r] = r;
                return;
            }

            int n = inst.Size;
            int box = (int)Math.Sqrt(n);
            int cells = n * n;
            var allowed = new bool[cells * n];
            for (int r = 0; r < n; r++)
            {
                for (int c = 0; c < n; c++)
                {
                    int clue = inst.Puzzle[r * n + c] - '0';
                    if (clue > 0)
                    {
                        allowed[(r * n + c) * n + (clue - 1)] = true;
                        continue;
                    }
                    for (int d = 0; d < n; d++) allowed[(r * n + c) * n + d] = true;
                }
            }
            // Un triplet candidat doit etre compatible avec les indices donnes.
            for (int r = 0; r < n; r++)
            {
                for (int c = 0; c < n; c++)
                {
                    int b = (r / box) * box + (c / box);
                    for (int d = 0; d < n; d++)
                    {
                        int idx = (r * n + c) * n + d;
                        if (!allowed[idx]) continue;
                        int value = d + 1;
                        for (int k = 0; k < cells; k++)
                        {
                            if (k == r * n + c) continue;
                            int kr = k / n, kc = k % n;
                            int kb = (kr / box) * box + (kc / box);
                            int clue = inst.Puzzle[k] - '0';
                            if (clue == 0) continue;
                            bool sameRow = kr == r;
                            bool sameCol = kc == c;
                            bool sameBox = kb == b;
                            if ((sameRow || sameCol || sameBox) && clue == value)
                            {
                                allowed[idx] = false;
                                break;
                            }
                        }
                    }
                }
            }

            var rowList = new List<int>();
            for (int idx = 0; idx < allowed.Length; idx++)
            {
                if (allowed[idx]) rowList.Add(idx);
            }
            matrix = new bool[rowList.Count, 4 * cells];
            rowToCanonical = new int[rowList.Count];
            for (int i = 0; i < rowList.Count; i++)
            {
                int canonical = rowList[i];
                rowToCanonical[i] = canonical;
                int r = canonical / (n * n);
                int rem = canonical % (n * n);
                int c = rem / n;
                int d = rem % n;
                int cell = r * n + c;
                int b = (r / box) * box + (c / box);
                matrix[i, cell] = true;
                matrix[i, cells + r * n + d] = true;
                matrix[i, 2 * cells + c * n + d] = true;
                matrix[i, 3 * cells + b * n + d] = true;
            }
        }

        private static void RunInstance(Instance inst, int repeats, int warmup, int limit)
        {
            var encodeSamples = new List<double>();
            var solveSamples = new List<double>();
            List<int[]> solutions = null;
            var capped = false;
            bool[,] matrix = null;
            int[] rowToCanonical = null;

            for (int run = 0; run < warmup + repeats; run++)
            {
                var swEncode = Stopwatch.StartNew();
                Encode(inst, out matrix, out rowToCanonical);
                swEncode.Stop();

                var swSolve = Stopwatch.StartNew();
                var dlx = new Dlx();
                var found = new List<int[]>();
                foreach (var solution in dlx.Solve(matrix))
                {
                    found.Add(solution.RowIndexes.ToArray());
                    if (limit > 0 && found.Count >= limit) break;
                }
                swSolve.Stop();

                if (run >= warmup)
                {
                    encodeSamples.Add(swEncode.Elapsed.TotalMilliseconds);
                    solveSamples.Add(swSolve.Elapsed.TotalMilliseconds);
                }
                solutions = found;
                capped = limit > 0 && found.Count >= limit;
            }

            double encodeMs = Median(encodeSamples);
            double solveMs = Median(solveSamples);

            Console.WriteLine("RESULT " + inst.Id + " " + solutions.Count + " " + (capped ? 1 : 0) +
                              " " + encodeMs.ToString("F3", CultureInfo.InvariantCulture) +
                              " " + solveMs.ToString("F3", CultureInfo.InvariantCulture));
            foreach (var solution in solutions)
            {
                var canonical = solution.Select(i => rowToCanonical[i]).OrderBy(x => x).ToArray();
                Console.WriteLine("SOL " + inst.Id + " " + string.Join(" ", canonical.Select(x => x.ToString(CultureInfo.InvariantCulture))));
            }
        }

        private static double Median(List<double> samples)
        {
            if (samples.Count == 0) return 0.0;
            var sorted = samples.OrderBy(x => x).ToList();
            int mid = sorted.Count / 2;
            if (sorted.Count % 2 == 1) return sorted[mid];
            return (sorted[mid - 1] + sorted[mid]) / 2.0;
        }
    }
}
