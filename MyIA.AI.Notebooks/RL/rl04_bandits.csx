// Socle de code de la serie RL-04, cote C# -- homologue de rl04_bandits.py (#30042).
//
// Ce fichier reprend, a l'octet, les classes et fonctions que l'accretion
// `RL-04b-Bandits-Terrain-Collectif-CSharp.ipynb` definissait en tete de carnet
// (cellules 2 a 8 de sa version livree par #30976) ; les directives `using` en tete
// sont celles de sa cellule d'environnement. Il existe pour que l'accretion se
// tienne seule sans porter ces definitions : elle les charge par
// `#load "rl04_bandits.csx"` et travaille ensuite avec ces noms.
//
// Ces definitions sont celles de RL-04 (cellules 6, 14, 16, 19, 21, 27 et 31 du
// capstone `RL-04-Bandits-Manchots-CSharp.ipynb`), SANS les blocs de demonstration
// qui les suivent la-bas (tirages, figures, `bandit_test`) : un chargement qui
// tirerait des bras des l'ouverture rendrait la graine de l'accretion dependante
// de l'ordre des cellules. Trois des sept cellules portent en plus une ligne de
// confirmation (« ... definie »).
//
// L'implementation racontee -- comment chaque agent est construit, pourquoi, et ce
// que ses sorties disent -- reste dans RL-04. Ce fichier ne la remplace pas.
//
// Regenerer : le fichier suit la source ; toute modification de ces definitions
// dans le capstone doit etre repercutee ici comme dans rl04_bandits.py.
//
// Les directives `using` figurent ici ET dans la cellule d'environnement du
// carnet : un fichier charge par `#load` ne transmet pas ses `using` aux cellules
// suivantes (erreur CS0103), et les redeclarer dans le carnet n'est pas une erreur.

using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text;
using Microsoft.DotNet.Interactive.Formatting;

// Generateur xorshift64* seede : le protocole Monte-Carlo est reproductible,
// mais les tirages different de ceux du PCG64 utilise par NumPy.
public sealed class Xorshift64Star
{
    private ulong state;
    public Xorshift64Star(int seed)
    {
        state = seed == 0 ? 0x9E3779B97F4A7C15UL : unchecked((ulong)seed);
    }
    public ulong NextUInt64()
    {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        return unchecked(state * 2685821657736338717UL);
    }
    public double NextDouble()
    {
        return (NextUInt64() >> 11) * (1.0 / 9007199254740992.0);
    }
    public int NextInt(int n)
    {
        return (int)(NextDouble() * n);
    }
    public double NextNormal(double mean, double std)
    {
        // Box-Muller, branche cosinus : deux uniforms par echantillon.
        double u1 = 1.0 - NextDouble();
        double u2 = 1.0 - NextDouble();
        return mean + std * Math.Sqrt(-2.0 * Math.Log(u1)) * Math.Cos(2.0 * Math.PI * u2);
    }
}

// Outils numeriques du carnet, avec les conventions de NumPy qui comptent pour les sorties :
// argmax rend le PREMIER indice du maximum, std est l'ecart-type de population (ddof = 0),
// choice tire un uniforme par echantillon puis le cherche dans la CDF normalisee.
public static class BanditTools
{
    public static int ArgMax(double[] v)
    {
        int best = 0;
        for (int k = 1; k < v.Length; k++) if (v[k] > v[best]) best = k;
        return best;
    }
    public static double Mean(double[] a)
    {
        double s = 0;
        foreach (var x in a) s += x;
        return a.Length == 0 ? double.NaN : s / a.Length;
    }
    public static double Mean(int[] a)
    {
        double s = 0;
        foreach (var x in a) s += x;
        return a.Length == 0 ? double.NaN : s / a.Length;
    }
    public static double Std(double[] a)
    {
        double m = Mean(a), s = 0;
        foreach (var x in a) s += (x - m) * (x - m);
        return Math.Sqrt(s / a.Length);
    }
    public static double[] CumSum(double[] a)
    {
        var c = new double[a.Length];
        double s = 0;
        for (int i = 0; i < a.Length; i++) { s += a[i]; c[i] = s; }
        return c;
    }
    public static double[] CumSum(int[] a)
    {
        var c = new double[a.Length];
        double s = 0;
        for (int i = 0; i < a.Length; i++) { s += a[i]; c[i] = s; }
        return c;
    }
    public static int[] BinCount(int[] types, int k)
    {
        var counts = new int[k];
        foreach (var t in types) counts[t]++;
        return counts;
    }
    public static double[] BinWeighted(int[] types, double[] weights, int k)
    {
        var sums = new double[k];
        for (int i = 0; i < types.Length; i++) sums[types[i]] += weights[i];
        return sums;
    }
    public static int[] Choice(Xorshift64Star rng, int k, int n, double[] p)
    {
        var cdf = new double[k];
        double s = 0;
        for (int b = 0; b < k; b++) { s += p[b]; cdf[b] = s; }
        for (int b = 0; b < k; b++) cdf[b] /= cdf[k - 1];
        var draws = new int[n];
        for (int i = 0; i < n; i++)
        {
            double u = rng.NextDouble();
            int b = 0;
            while (b < k - 1 && cdf[b] <= u) b++;
            draws[i] = b;
        }
        return draws;
    }
    // Permutation de Fisher-Yates : pour i de n-1 a 1, j uniforme dans [0, i], echange.
    public static int[] Permutation(Xorshift64Star rng, int n)
    {
        var perm = new int[n];
        for (int i = 0; i < n; i++) perm[i] = i;
        for (int i = n - 1; i >= 1; i--)
        {
            int j = rng.NextInt(i + 1);
            (perm[i], perm[j]) = (perm[j], perm[i]);
        }
        return perm;
    }
    public static void Shuffle(Xorshift64Star rng, double[] a)
    {
        for (int i = a.Length - 1; i >= 1; i--)
        {
            int j = rng.NextInt(i + 1);
            (a[i], a[j]) = (a[j], a[i]);
        }
    }
    public static double[] Permute(double[] probs, int[] perm)
    {
        var r = new double[probs.Length];
        for (int k = 0; k < probs.Length; k++) r[k] = probs[perm[k]];
        return r;
    }
    // Moyenne mobile, mode 'valid' (fenetre glissante, longueur n - window + 1).
    public static double[] MovingAverage(double[] xs, int window)
    {
        var r = new double[xs.Length - window + 1];
        double s = 0;
        for (int i = 0; i < xs.Length; i++)
        {
            s += xs[i];
            if (i >= window) s -= xs[i - window];
            if (i >= window - 1) r[i - window + 1] = s / window;
        }
        return r;
    }
    public static string F(double v, string fmt) => v.ToString(fmt, CultureInfo.InvariantCulture);
}

// Bandit manchot a K bras avec distribution de Bernoulli.
//
// Chaque bras k retourne 1 avec probabilite mu[k], 0 sinon. Les probabilites mu[k] sont
// tirees uniformement au depart (ou fixees manuellement).
//
// Le bandit enregistre dans optimal_trace la probabilite du meilleur bras AU MOMENT de
// chaque tirage. Sur un terrain stationnaire ce trace est constant, et le regret usuel
// t * mu* s'en deduit exactement. Ce trace devient indispensable quand la VALEUR du
// meilleur bras change en cours de partie (distribution qui derive, sous-ensemble d'armes
// renouvele). Une simple permutation des memes probabilites ne suffit PAS a le rendre
// utile : elle deplace la *position* du meilleur bras, pas sa *valeur*.
public class BernoulliBandit
{
    public int n_arms;
    public Xorshift64Star rng;
    public double[] probs;
    public int best_arm;
    public double best_prob;
    public List<double> optimal_trace = new List<double>();

    // Decalage fixe du flux de recompense : voir le commentaire du constructeur.
    public const int REWARD_STREAM_OFFSET = 7_919;

    public BernoulliBandit(int n_arms, double[] probs = null, int? seed = null)
    {
        this.n_arms = n_arms;
        // Deux instances de xorshift64* seedees avec le meme entier deroulent le meme flux,
        // uniforme par uniforme. Or le carnet donne la meme graine au bandit et a l'agent qui
        // l'explore : le i-eme tirage d'exploration serait alors le MEME uniforme que la
        // i-eme recompense (mesure : les estimations de l'essaim devenaient une fonction
        // deterministe des types). Le flux de recompense derive donc la graine d'un decalage
        // fixe, comme les flux deja derives des sous-classes ; le generateur est inchange.
        // Graine absente : la constante d'or du generateur (cas jamais exerce dans ce carnet).
        this.rng = new Xorshift64Star(seed == null ? 0 : seed.Value + REWARD_STREAM_OFFSET);
        if (probs != null)
        {
            if (probs.Length != n_arms) throw new ArgumentException("Taille de probs incompatible avec n_arms");
            this.probs = (double[])probs.Clone();
        }
        else
        {
            this.probs = new double[n_arms];
            for (int k = 0; k < n_arms; k++) this.probs[k] = 0.1 + 0.8 * this.rng.NextDouble();
        }
        this.best_arm = BanditTools.ArgMax(this.probs);
        this.best_prob = this.probs[this.best_arm];
    }

    // Tire le bras arm et retourne 1 (succes) ou 0 (echec).
    public virtual int Pull(int arm)
    {
        optimal_trace.Add(best_prob);
        return rng.NextDouble() < probs[arm] ? 1 : 0;
    }

    public override string ToString()
    {
        var arms = probs.Select(p => p.ToString("0.000", CultureInfo.InvariantCulture));
        return $"BernoulliBandit({n_arms} arms: [{string.Join(", ", arms)}])";
    }
}

// Bandit de Bernoulli dont le terrain change de regime.
//
// Toutes les switch_every tirages, le vecteur de probabilites est permute : le meme
// multiensemble de bras est redistribue sur d'autres positions, donc le bras optimal se
// deplace sans que le probleme devienne plus difficile en moyenne. La permutation
// conserve le multiensemble, donc max(probs) reste constant et optimal_trace enregistre
// la meme valeur a chaque pas : ce qui a change, c'est *quel* bras atteint ce maximum.
// switch_every = null redonne exactement le bandit stationnaire.
public class SwitchingBernoulliBandit : BernoulliBandit
{
    public int? switch_every;
    public Xorshift64Star perm_rng;
    public int t;

    public SwitchingBernoulliBandit(int n_arms, double[] probs = null, int? seed = null, int? switch_every = null)
        : base(n_arms, probs, seed)
    {
        this.switch_every = switch_every;
        // RNG separe : la permutation ne consomme pas les tirages des bras.
        this.perm_rng = new Xorshift64Star(seed == null ? 0 : seed.Value + 10_000);
        this.t = 0;
    }

    public override int Pull(int arm)
    {
        if (switch_every.HasValue && t > 0 && t % switch_every.Value == 0)
        {
            probs = BanditTools.Permute(probs, BanditTools.Permutation(perm_rng, n_arms));
            best_arm = BanditTools.ArgMax(probs);
            best_prob = probs[best_arm];
        }
        t++;
        return base.Pull(arm);
    }
}

// Bandit dont la VALEUR des bras change, pas seulement leur position.
//
// Toutes les switch_every tirages, les probabilites sont redessinees : le multiensemble
// est permute, puis chaque bras est decale d'un bruit gaussien d'ecart-type spread.
// Consequence mesuree : max(probs) prend des dizaines de valeurs sur un run, et le
// regret par pas change en cours de partie. C'est le seul terrain du carnet qui exerce
// reellement le mecanisme optimal_trace de run_agent.
//
// L'horloge avance par ECHANTILLON consomme (Advance), pas par appel : les dynamiques
// collectives lisent probs sans passer par Pull, elles doivent donc appeler
// Advance(n_echantillons_du_tour) explicitement pour voir le regime bouger.
public class ValueRegimeBandit : BernoulliBandit
{
    public double[] base_probs;
    public int? switch_every;
    public double spread;
    public int t;
    public Xorshift64Star switch_rng;

    public ValueRegimeBandit(int n_arms, double[] probs = null, int? seed = null, int? switch_every = 1000, double spread = 0.4)
        : base(n_arms, probs, seed)
    {
        this.base_probs = (double[])this.probs.Clone();
        this.switch_every = switch_every;
        this.spread = spread;
        this.t = 0;
        this.switch_rng = new Xorshift64Star(seed == null ? 0 : seed.Value + 77);
    }

    protected void _new_regime()
    {
        var vals = (double[])base_probs.Clone();
        BanditTools.Shuffle(switch_rng, vals);
        for (int k = 0; k < n_arms; k++)
        {
            double v = vals[k] + switch_rng.NextNormal(0.0, spread);
            vals[k] = Math.Min(0.98, Math.Max(0.02, v));
        }
        probs = vals;
        best_arm = BanditTools.ArgMax(probs);
        best_prob = probs[best_arm];
    }

    public virtual void Advance(int k = 1)
    {
        for (int i = 0; i < k; i++)
        {
            if (switch_every.HasValue && t > 0 && t % switch_every.Value == 0)
                _new_regime();
            t++;
        }
    }

    public override int Pull(int arm)
    {
        Advance(1);
        return base.Pull(arm);
    }
}

Console.WriteLine("Classes BernoulliBandit, SwitchingBernoulliBandit et ValueRegimeBandit definies");

// Outils de figure : SVG compose a la main (BCL seule). SvgChart = primitives, SvgPanel = un panneau cartesien.
public static class SvgChart
{
    public static string F(double x) => x.ToString("F2", CultureInfo.InvariantCulture);
    public static string Esc(string s) => s.Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;");
    public static string Text(double x, double y, string s, string anchor = "start", int size = 12) =>
        $"<text x='{F(x)}' y='{F(y)}' text-anchor='{anchor}' font-family='sans-serif' font-size='{size}'>{Esc(s)}</text>";
    public static string Line(double x1, double y1, double x2, double y2, string color, double width = 1.0, bool dashed = false) =>
        $"<line x1='{F(x1)}' y1='{F(y1)}' x2='{F(x2)}' y2='{F(y2)}' stroke='{color}' stroke-width='{F(width)}'{(dashed ? " stroke-dasharray='6 4'" : "")}/>";
    public static string Polyline(IReadOnlyList<(double x, double y)> points, string color, double width = 2.0, bool dashed = false) =>
        $"<polyline fill='none' stroke='{color}' stroke-width='{F(width)}'{(dashed ? " stroke-dasharray='6 4'" : "")} points='{string.Join(" ", points.Select(p => F(p.x) + "," + F(p.y)))}'/>";
    public static string Markers(IReadOnlyList<(double x, double y)> points, string color, double radius = 3.0) =>
        string.Join("", points.Select(p => $"<circle cx='{F(p.x)}' cy='{F(p.y)}' r='{F(radius)}' fill='{color}'/>"));
    public static string Rect(double x, double y, double w, double h, string fill, string stroke = "none") =>
        $"<rect x='{F(x)}' y='{F(y)}' width='{F(w)}' height='{F(h)}' fill='{fill}' stroke='{stroke}'/>";
    public static IReadOnlyList<(double x, double y)> Downsample(IReadOnlyList<(double x, double y)> points, int maxPoints)
    {
        if (points.Count <= maxPoints) return points;
        double step = (points.Count - 1) / (double)(maxPoints - 1);
        var kept = new List<(double x, double y)>(maxPoints);
        for (int i = 0; i < maxPoints - 1; i++) kept.Add(points[(int)Math.Round(i * step)]);
        kept.Add(points[^1]);
        return kept;
    }
    public static double[] NiceTicks(double lo, double hi, int intervals = 5)
    {
        if (hi <= lo) hi = lo + 1;
        double raw = (hi - lo) / intervals, mag = Math.Pow(10, Math.Floor(Math.Log10(raw))), norm = raw / mag;
        double step = (norm >= 3.5 ? 5 : norm >= 1.5 ? 2 : 1) * mag;
        var ticks = new List<double>();
        for (double v = Math.Ceiling(lo / step) * step; v <= hi + step / 1000; v += step) ticks.Add(v);
        return ticks.ToArray();
    }
    public static double[] LogTicks(double lo, double hi)
    {
        var ticks = new List<double>();
        int k0 = (int)Math.Floor(Math.Log10(lo)), k1 = (int)Math.Ceiling(Math.Log10(hi));
        for (int k = k0; k <= k1; k++)
            foreach (var m in new[] { 1.0, 2.0, 5.0 })
            {
                double v = m * Math.Pow(10, k);
                if (v >= lo / 1.0001 && v <= hi * 1.0001 && !ticks.Contains(v)) ticks.Add(v);
            }
        ticks.Sort();
        if (ticks.Count > 8) ticks.RemoveAll(v => Math.Abs(Math.Log10(v) - Math.Round(Math.Log10(v))) > 1e-9);
        return ticks.ToArray();
    }
    public static string TickLabel(double v)
    {
        if (Math.Abs(v) >= 1e6 || (Math.Abs(v) > 0 && Math.Abs(v) < 1e-3)) return v.ToString("0e+0", CultureInfo.InvariantCulture);
        if (Math.Abs(v - Math.Round(v)) < 1e-9 * Math.Max(1.0, Math.Abs(v))) return ((long)Math.Round(v)).ToString(CultureInfo.InvariantCulture);
        return v.ToString("0.###", CultureInfo.InvariantCulture);
    }
}

public sealed class SvgPanel
{
    public readonly double Bx, By, Bw, Bh, X0, Y0, W, H, XMin, XMax, YMin, YMax;
    public readonly bool LogX;
    public SvgPanel(double bx, double by, double bw, double bh, double xmin, double xmax, double ymin, double ymax, bool logX = false)
    {
        Bx = bx; By = by; Bw = bw; Bh = bh; XMin = xmin; XMax = xmax; YMin = ymin; YMax = ymax; LogX = logX;
        X0 = bx + 62; Y0 = by + 30; W = bw - 62 - 14; H = bh - 30 - 44;
    }
    public double Px(double x) => X0 + (LogX ? (Math.Log(x) - Math.Log(XMin)) / (Math.Log(XMax) - Math.Log(XMin)) : (x - XMin) / (XMax - XMin)) * W;
    public double Py(double y) => Y0 + H - (y - YMin) / (YMax - YMin) * H;
    public string Frame(string title, string xlabel = "", string ylabel = "", double[] xTicks = null, double[] yTicks = null)
    {
        var sb = new StringBuilder();
        sb.Append(SvgChart.Rect(X0, Y0, W, H, "#ffffff", "#333333"));
        yTicks ??= SvgChart.NiceTicks(YMin, YMax);
        xTicks ??= LogX ? SvgChart.LogTicks(XMin, XMax) : SvgChart.NiceTicks(XMin, XMax, 8);
        foreach (var v in yTicks)
        {
            if (v < YMin - 1e-9 || v > YMax + 1e-9) continue;
            sb.Append(SvgChart.Line(X0, Py(v), X0 + W, Py(v), "#e0e0e0"));
            sb.Append(SvgChart.Text(X0 - 6, Py(v) + 3.5, SvgChart.TickLabel(v), "end", 10));
        }
        foreach (var v in xTicks)
        {
            if (v < XMin - 1e-9 || v > XMax + 1e-9) continue;
            sb.Append(SvgChart.Line(Px(v), Y0 + H, Px(v), Y0 + H + 4, "#333333"));
            sb.Append(SvgChart.Text(Px(v), Y0 + H + 15, SvgChart.TickLabel(v), "middle", 10));
        }
        if (title != "") sb.Append(SvgChart.Text(X0 + W / 2, Y0 - 9, title, "middle", 13));
        if (xlabel != "") sb.Append(SvgChart.Text(X0 + W / 2, Y0 + H + 34, xlabel, "middle", 11));
        if (ylabel != "") sb.Append($"<text transform='translate({SvgChart.F(Bx + 14)} {SvgChart.F(Y0 + H / 2)}) rotate(-90)' text-anchor='middle' font-family='sans-serif' font-size='11'>{SvgChart.Esc(ylabel)}</text>");
        return sb.ToString();
    }
    public string Series(IReadOnlyList<(double x, double y)> points, string color, double width = 1.8, bool dashed = false, int maxPoints = 300)
    {
        var kept = SvgChart.Downsample(points, maxPoints);
        var mapped = kept.Select(p => (x: Px(p.x), y: Py(p.y))).ToArray();
        return SvgChart.Polyline(mapped, color, width, dashed);
    }
    public string Legend(params (string label, string color, bool dashed)[] items)
    {
        var sb = new StringBuilder();
        double x = X0 + 10, y = Y0 + 12;
        foreach (var it in items)
        {
            sb.Append(SvgChart.Line(x, y - 4, x + 20, y - 4, it.color, 2.0, it.dashed));
            sb.Append(SvgChart.Text(x + 25, y, it.label, "start", 10));
            y += 13;
        }
        return sb.ToString();
    }
}

Console.WriteLine("Outils de figure SvgChart/SvgPanel definis");

// Execute un agent sur un bandit pendant n_steps pas de temps.
//
// agent_fn : fonction (bandit, n_steps, seed) -> (actions, rewards)
// Retourne : actions, rewards, cumulative_rewards, regret.
//
// Le regret est calcule contre LE MEILLEUR BRAS DE CHAQUE INSTANT, lu dans
// bandit.optimal_trace, et non contre un mu* fige. Les deux formules coincident
// tant que la VALEUR du meilleur bras ne change pas : c'est le cas du terrain
// stationnaire, et c'est aussi le cas du terrain permute de la section 6, ou la
// permutation conserve le multiensemble. Elles ne divergent que si cette valeur
// varie en cours de partie. Le controle ci-dessous refuse de rendre un regret
// faux en silence.
public record AgentRun(int[] actions, int[] rewards, double[] cumulative_rewards, double[] regret);

AgentRun run_agent(BernoulliBandit bandit, Func<BernoulliBandit, int, int, (int[] actions, int[] rewards)> agent_fn, int n_steps, int seed = 42)
{
    bandit.optimal_trace.Clear();
    var (actions, rewards) = agent_fn(bandit, n_steps, seed);
    var cumulative_rewards = BanditTools.CumSum(rewards);
    var trace = bandit.optimal_trace;
    if (trace.Count != n_steps)
        throw new InvalidOperationException($"optimal_trace compte {trace.Count} tirages pour {n_steps} pas : l'agent n'effectue pas exactement un tirage par pas de temps.");
    var optimal_reward = BanditTools.CumSum(trace.ToArray());
    var regret = new double[n_steps];
    for (int t = 0; t < n_steps; t++) regret[t] = optimal_reward[t] - cumulative_rewards[t];
    return new AgentRun(actions, rewards, cumulative_rewards, regret);
}

Console.WriteLine("Fonction run_agent definie");

// Agent aleatoire : choisit un bras uniformement au hasard.
(int[] actions, int[] rewards) random_agent(BernoulliBandit bandit, int n_steps, int seed = 42)
{
    var rng = new Xorshift64Star(seed);
    var actions = new int[n_steps];
    for (int t = 0; t < n_steps; t++) actions[t] = rng.NextInt(bandit.n_arms);
    var rewards = new int[n_steps];
    for (int t = 0; t < n_steps; t++) rewards[t] = bandit.Pull(actions[t]);
    return (actions, rewards);
}

Console.WriteLine("Fonction random_agent definie");

// Agent glouton : estime la valeur de chaque bras et choisit toujours le meilleur.
//
// n_warmup : nombre de tirages initiaux par bras pour avoir une premiere estimation.
(int[] actions, int[] rewards) greedy_agent(BernoulliBandit bandit, int n_steps, int seed = 42, int n_warmup = 10)
{
    var rng = new Xorshift64Star(seed);
    var counts = new double[bandit.n_arms];
    var values = new double[bandit.n_arms];
    var actions = new List<int>();
    var rewards = new List<int>();

    // Phase d'initialisation : tirer chaque bras n_warmup fois
    for (int arm = 0; arm < bandit.n_arms; arm++)
    {
        for (int i = 0; i < n_warmup; i++)
        {
            int reward = bandit.Pull(arm);
            counts[arm] += 1;
            values[arm] += (reward - values[arm]) / counts[arm];
            actions.Add(arm);
            rewards.Add(reward);
        }
    }

    // Phase gloutonne
    while (actions.Count < n_steps)
    {
        int arm = BanditTools.ArgMax(values);
        int reward = bandit.Pull(arm);
        counts[arm] += 1;
        values[arm] += (reward - values[arm]) / counts[arm];
        actions.Add(arm);
        rewards.Add(reward);
    }

    return (actions.ToArray(), rewards.ToArray());
}

Console.WriteLine("Fonction greedy_agent definie");

// Agent epsilon-greedy avec epsilon fixe.
//
// Parametres :
//   bandit : instance de BernoulliBandit
//   n_steps : nombre de pas de temps
//   seed : graine aleatoire
//   epsilon : probabilite d'exploration (0 = greedy, 1 = random)
(int[] actions, int[] rewards) epsilon_greedy_agent(BernoulliBandit bandit, int n_steps, int seed = 42, double epsilon = 0.1)
{
    var rng = new Xorshift64Star(seed);
    var counts = new double[bandit.n_arms];
    var values = new double[bandit.n_arms];
    var actions = new List<int>();
    var rewards = new List<int>();

    for (int t = 0; t < n_steps; t++)
    {
        int arm;
        if (rng.NextDouble() < epsilon)
        {
            arm = rng.NextInt(bandit.n_arms);
        }
        else
        {
            arm = BanditTools.ArgMax(values);
        }

        int reward = bandit.Pull(arm);
        counts[arm] += 1;
        values[arm] += (reward - values[arm]) / counts[arm];
        actions.Add(arm);
        rewards.Add(reward);
    }

    return (actions.ToArray(), rewards.ToArray());
}

Console.WriteLine("Fonction epsilon_greedy_agent definie");

// Agent UCB1 (Upper Confidence Bound).
//
// Parametres :
//   bandit : instance de BernoulliBandit
//   n_steps : nombre de pas de temps
//   seed : graine aleatoire (non utilisee : UCB1 est deterministe, conservee pour la signature commune)
//   c : parametre d'exploration (typiquement sqrt(2) ou 2.0)
(int[] actions, int[] rewards) ucb_agent(BernoulliBandit bandit, int n_steps, int seed = 42, double c = 2.0)
{
    var rng = new Xorshift64Star(seed);
    var counts = new double[bandit.n_arms];
    var values = new double[bandit.n_arms];
    var actions = new List<int>();
    var rewards = new List<int>();

    // Phase d'initialisation : tirer chaque bras une fois
    for (int arm = 0; arm < bandit.n_arms; arm++)
    {
        int reward = bandit.Pull(arm);
        counts[arm] = 1;
        values[arm] = reward;
        actions.Add(arm);
        rewards.Add(reward);
    }

    for (int t = bandit.n_arms + 1; t <= n_steps; t++)
    {
        // Calcul du score UCB pour chaque bras
        var ucb_values = new double[bandit.n_arms];
        for (int a = 0; a < bandit.n_arms; a++)
        {
            ucb_values[a] = values[a] + c * Math.Sqrt(Math.Log(t) / counts[a]);
        }
        int arm = BanditTools.ArgMax(ucb_values);

        int reward = bandit.Pull(arm);
        counts[arm] += 1;
        values[arm] += (reward - values[arm]) / counts[arm];
        actions.Add(arm);
        rewards.Add(reward);
    }

    return (actions.ToArray(), rewards.ToArray());
}

Console.WriteLine("Fonction ucb_agent definie");
