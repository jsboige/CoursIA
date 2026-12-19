#nullable enable
// ---------------------------------------------------------------------------
//  MayBistableBcl.cs — modele de paturage de May (1977) + chaine d'indicateurs
//  EWS en BCL, charge par le jumeau C# de ICT-05-AttractorLandscapesEWS.
//
//  Provenance : port fidelle, fonction par fonction, des deux modules du
//  package `ict` de la source Python :
//    * `ict/bistable.py`        -> classe `GrazingModel`
//    * `ict/early_warning.py`   -> classe statique `Ews`
//    * `numpy.roots` (cubique)  -> `Cubic.RealRoots` (Cardano/trig + Newton)
//    * `scipy.stats.spearmanr`  -> `Stats.SpearmanR` (rangs moyens aux ex
//                                  aequo, Pearson sur les rangs)
//
//  Zero dependance : BCL seule (aucun NuGet, aucun reseau).
//
//  Parite avec la source :
//    * coeur DETERMINISTE (racines, equilibres, c_fold, potentiel, derivees)
//      identique a la source a 1e-6 pres — atteste par les assertions du
//      carnet (`MayVerif.ExigerProche`) ;
//    * trajectoires STOCHASTIQUES (Euler-Maruyama) : meme scheme, memes
//      lois, mais tirage par `Rng` (Box-Muller sur System.Random) au lieu du
//      PCG64+Ziggurat de numpy — DIVERGENCE DECLAREE, atteste en fin de
//      carnet (precedent du jumeau ICT-03c).
// ---------------------------------------------------------------------------
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

/// <summary>Culture invariante epinglee : le point decimal des sorties ne depend
/// pas de la machine. L'initialiseur de module s'execute au chargement du
/// fichier (un fichier charge par `#load` ne doit pas porter d'instruction de
/// niveau superieur).</summary>
public static class CultureGlobaleMay
{
    [System.Runtime.CompilerServices.ModuleInitializer]
    public static void Epingler()
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        CultureInfo.DefaultThreadCurrentUICulture = CultureInfo.InvariantCulture;
    }
}

// --------------------------------------------------------------------------- #
//  Racines reelles d'un cubique (remplacement de numpy.roots sur ce polynome)
// --------------------------------------------------------------------------- #
public static class Cubic
{
    /// <summary>Racines reelles de x^3 + a2 x^2 + a1 x + a0, triees croissant.
    /// Forme deperee t^3 + p t + q (x = t - a2/3) : Cardano si discriminant
    /// positif, trigonometrique si negatif, racines multiples au seuil ;
    /// chaque racine est lustr par deux pas de Newton sur le polynome d'origine.</summary>
    public static List<double> RealRoots(double a2, double a1, double a0)
    {
        double p = a1 - a2 * a2 / 3.0;
        double q = 2.0 * a2 * a2 * a2 / 27.0 - a2 * a1 / 3.0 + a0;
        double q2 = q * q / 4.0;
        double p3 = p * p * p / 27.0;
        double D = q2 + p3;
        double scale = Math.Max(Math.Abs(q2), Math.Max(Math.Abs(p3), 1e-30));
        var ts = new List<double>();

        if (D > 1e-9 * scale)
        {
            // une seule racine reelle
            double s = Math.Sqrt(D);
            ts.Add(Math.Cbrt(-q / 2.0 + s) + Math.Cbrt(-q / 2.0 - s));
        }
        else if (Math.Abs(p) < 1e-9 * Math.Max(1.0, Math.Abs(a2)))
        {
            // racine triple
            ts.Add(0.0);
        }
        else if (D >= -1e-9 * scale)
        {
            // racines multiples : t1 simple, t2 double
            ts.Add(3.0 * q / p);
            ts.Add(-3.0 * q / (2.0 * p));
        }
        else
        {
            // trois racines reelles distinctes (forme trigonometrique)
            double r = Math.Sqrt(-p / 3.0);
            double arg = (3.0 * q) / (2.0 * p) * Math.Sqrt(-3.0 / p);
            arg = Math.Max(-1.0, Math.Min(1.0, arg));
            double phi = Math.Acos(arg);
            for (int k = 0; k < 3; k++)
                ts.Add(2.0 * r * Math.Cos(phi / 3.0 - 2.0 * Math.PI * k / 3.0));
        }

        // lustre de Newton sur le polynome d'origine, puis filtre > 1e-9
        var roots = new List<double>();
        foreach (var t0 in ts)
        {
            double t = t0 - a2 / 3.0; // x = t - a2/3 (forme deperee)
            for (int i = 0; i < 2; i++)
            {
                // lustre de Newton sur le polynome d'origine x^3 + a2 x^2 + a1 x + a0
                double fx = t * t * t + a2 * t * t + a1 * t + a0;
                double dfx = 3.0 * t * t + 2.0 * a2 * t + a1;
                if (Math.Abs(dfx) > 1e-30) t -= fx / dfx;
            }
            if (t > 1e-9) roots.Add(t);
        }
        roots.Sort();
        return roots;
    }
}

// --------------------------------------------------------------------------- #
//  Generateur stochastique du jumeau (divergence declaree : Box-Muller sur
//  System.Random, au lieu de PCG64+Ziggurat de numpy)
// --------------------------------------------------------------------------- #
public sealed class Rng
{
    private readonly System.Random _r;
    private double? _spare;

    public Rng(int seed) { _r = new System.Random(seed); }

    public double StandardNormal()
    {
        if (_spare.HasValue)
        {
            double v = _spare.Value;
            _spare = null;
            return v;
        }
        double u1;
        do { u1 = _r.NextDouble(); } while (u1 <= 0.0);
        double u2 = _r.NextDouble();
        double mag = Math.Sqrt(-2.0 * Math.Log(u1));
        _spare = mag * Math.Sin(2.0 * Math.PI * u2);
        return mag * Math.Cos(2.0 * Math.PI * u2);
    }

    /// <summary>Entier uniforme dans [0, max) — sert au nul de permutation
    /// (etiquetettes melangees) : meme generateur que les trajectoires.</summary>
    public int Next(int max) => _r.Next(max);
}

// --------------------------------------------------------------------------- #
//  Modele de paturage de May (port de ict/bistable.py, classe GrazingModel)
// --------------------------------------------------------------------------- #
public sealed class GrazingModel
{
    public readonly double R, K, H;

    // Le parametre `K` masque le champ `K` : `K = K;` s'auto-assignerait
    // (CS1717) et laisserait le CHAMP a zero (CS0649) — d'ou des racines
    // positives nulles et un c_fold NaN. Le `this.` explicite est obligatoire.
    // (Nom de parametre `K` conserve : c'est le mot-cle de la source Python.)
    public GrazingModel(double r = 1.0, double K = 10.0, double h = 1.0)
    { R = r; this.K = K; H = h; }

    // -- champ de vitesse et derivees --------------------------------------- #
    /// <summary>dx/dt au point x pour une pression de broutage c.</summary>
    public double Rate(double x, double c)
        => R * x * (1 - x / K) - c * x * x / (x * x + H * H);

    /// <summary>Derivee df/dx (valeur propre locale ; < 0 => equilibre stable).</summary>
    public double RatePrime(double x, double c)
    {
        double graze = 2 * x * H * H / Math.Pow(x * x + H * H, 2);
        return R * (1 - 2 * x / K) - c * graze;
    }

    /// <summary>Potentiel effectif V(x) tel que dx/dt = -dV/dx
    /// (antiderivee exacte du champ, aucun ajustement).</summary>
    public double Potential(double x, double c)
        => -R * x * x / 2 + R * x * x * x / (3 * K) + c * x - c * H * Math.Atan(x / H);

    // -- equilibres et bifurcation ------------------------------------------ #
    private List<double> PositiveRoots(double c)
    {
        // equilibres non nuls : racines du cubique
        //   x^3 - K x^2 + (h^2 + cK/r) x - K h^2 = 0
        return Cubic.RealRoots(-K, H * H + c * K / R, -K * H * H);
    }

    public record Equilibre(double X, bool Stable);

    /// <summary>Liste (x*, stable) des equilibres (l'etat nu x=0 inclus).</summary>
    public List<Equilibre> Equilibria(double c)
    {
        var xs = new List<double> { 0.0 };
        xs.AddRange(PositiveRoots(c));
        return xs.Select(x => new Equilibre(x, RatePrime(x, c) < 0)).ToList();
    }

    /// <summary>Localise c_fold : plus grand c ou subsiste un equilibre haut
    /// (au-dela, le cubique n'a plus de racine positive — le pli a eu lieu).</summary>
    public double FindFold(double cLo = 1.5, double cHi = 3.5, int n = 4000)
    {
        double last = double.NaN;
        for (int i = 0; i < n; i++)
        {
            double c = cLo + (cHi - cLo) * i / (n - 1);
            if (PositiveRoots(c).Count >= 2) last = c;
        }
        return last;
    }

    /// <summary>Pour chaque c, (c, x*, stable) pour tout equilibre
    /// (diagramme de bifurcation).</summary>
    public (double[] Cs, double[] Xs, bool[] Stables) BifurcationBranches(double[] cGrid)
    {
        var cs = new List<double>();
        var xs = new List<double>();
        var st = new List<bool>();
        foreach (double c in cGrid)
            foreach (var e in Equilibria(c))
            { cs.Add(c); xs.Add(e.X); st.Add(e.Stable); }
        return (cs.ToArray(), xs.ToArray(), st.ToArray());
    }

    // -- integration --------------------------------------------------------- #
    /// <summary>Relaxe deterministe depuis x0 vers l'equilibre atteint (Euler).</summary>
    public double Relax(double x0, double c, double dt = 0.01, int steps = 20000)
    {
        double x = x0;
        for (int i = 0; i < steps; i++)
            x = Math.Max(0.0, x + dt * Rate(x, c));
        return x;
    }

    /// <summary>Trajectoire stochastique (Euler-Maruyama), bruit additif sigma,
    /// reflexion a 0. c constant : regime quasi-stationnaire pour les EWS.</summary>
    public double[] SimulateSde(double c, double x0, double sigma, double dt, int T, int seed)
    {
        var g = new Rng(seed);
        double sq = Math.Sqrt(dt);
        double x = x0;
        var xs = new double[T];
        for (int t = 0; t < T; t++)
        {
            x = x + dt * Rate(x, c) + sigma * sq * g.StandardNormal();
            if (x < 0.0) x = 0.0;
            xs[t] = x;
        }
        return xs;
    }

    /// <summary>Trajectoire ou c glisse lineairement de c0 a c1 (rampe) —
    /// la version non-stationnaire qui traverse le pli.</summary>
    public (double[] Xs, double[] Cs) SimulateRamp(double c0, double c1, double x0,
        double sigma, double dt, int T, int seed)
    {
        var g = new Rng(seed);
        double sq = Math.Sqrt(dt);
        double x = x0;
        var xs = new double[T];
        var cs = new double[T];
        for (int t = 0; t < T; t++)
        {
            double c = c0 + (c1 - c0) * t / T;
            x = x + dt * Rate(x, c) + sigma * sq * g.StandardNormal();
            if (x < 0.0) x = 0.0;
            xs[t] = x; cs[t] = c;
        }
        return (xs, cs);
    }
}

// --------------------------------------------------------------------------- #
//  Signaux precurseurs (port de ict/early_warning.py)
// --------------------------------------------------------------------------- #
public static class Ews
{
    /// <summary>Sous-echantillonne la serie d'un facteur (un point sur N).</summary>
    public static double[] Thin(double[] x, int factor)
    {
        if (factor < 1) throw new ArgumentException("factor doit etre >= 1");
        var out_ = new double[(x.Length - 1) / factor + 1];
        for (int i = 0, j = 0; i < x.Length; i += factor) out_[j++] = x[i];
        return out_;
    }

    private static double[] GaussianKernel(double sigma)
    {
        int radius = (int)(4.0 * sigma + 0.5);
        var k = new double[2 * radius + 1];
        double sum = 0;
        for (int i = 0; i < k.Length; i++)
        {
            double t = i - radius;
            k[i] = Math.Exp(-(t * t) / (2.0 * sigma * sigma));
            sum += k[i];
        }
        for (int i = 0; i < k.Length; i++) k[i] /= sum;
        return k;
    }

    /// <summary>Lissage gaussien (estimation de la tendance lente).
    /// Bords par reflexion (np.pad mode='reflect') + convolution 'valid'.</summary>
    public static double[] GaussianSmooth(double[] x, double sigma)
    {
        if (sigma <= 0) return (double[])x.Clone();
        double[] k = GaussianKernel(sigma);
        int R = k.Length / 2;
        int n = x.Length;
        // xp de longueur n + 2R : gauche = x[R], ..., x[1] ; droite = x[n-R-1], ..., x[n-2]
        var out_ = new double[n];
        for (int i = 0; i < n; i++)
        {
            double s = 0;
            for (int j = 0; j < k.Length; j++)
            {
                int idx = i + j - R;           // indice dans le vecteur reflet
                if (idx < 0) idx = -idx;       // reflexion a gauche
                else if (idx >= n) idx = 2 * n - 2 - idx; // reflexion a droite
                s += k[j] * x[idx];
            }
            out_[i] = s;
        }
        return out_;
    }

    /// <summary>Retire la tendance lente : residus = serie - lissage gaussien.</summary>
    public static double[] Detrend(double[] x, double sigma)
    {
        double[] s = GaussianSmooth(x, sigma);
        var out_ = new double[x.Length];
        for (int i = 0; i < x.Length; i++) out_[i] = x[i] - s[i];
        return out_;
    }

    /// <summary>Autocorrelation de retard 1 (scalaire) d'une serie.</summary>
    public static double Lag1Autocorr(double[] x)
    {
        int n = x.Length;
        double am = 0, bm = 0;
        for (int i = 0; i < n - 1; i++) am += x[i];
        am /= n - 1;
        for (int i = 1; i < n; i++) bm += x[i];
        bm /= n - 1;
        double num = 0, da = 0, db = 0;
        for (int i = 0; i < n - 1; i++)
        {
            double a = x[i] - am, b = x[i + 1] - bm;
            num += a * b; da += a * a; db += b * b;
        }
        double den = Math.Sqrt(da * db);
        return den == 0.0 ? double.NaN : num / den;
    }

    /// <summary>Variance sur fenetre glissante de largeur window (ddof=0).</summary>
    public static double[] RollingVariance(double[] x, int window)
    {
        if (window < 2 || window > x.Length)
            throw new ArgumentException("window doit verifier 2 <= window <= len(x)");
        var out_ = new double[x.Length - window + 1];
        for (int i = 0; i < out_.Length; i++)
        {
            double m = 0;
            for (int j = 0; j < window; j++) m += x[i + j];
            m /= window;
            double v = 0;
            for (int j = 0; j < window; j++)
            { double d = x[i + j] - m; v += d * d; }
            out_[i] = v / window;
        }
        return out_;
    }

    /// <summary>AR1 sur fenetre glissante de largeur window.</summary>
    public static double[] RollingLag1Autocorr(double[] x, int window)
    {
        if (window < 3 || window > x.Length)
            throw new ArgumentException("window doit verifier 3 <= window <= len(x)");
        var out_ = new double[x.Length - window + 1];
        for (int i = 0; i < out_.Length; i++)
        {
            double am = 0, bm = 0;
            for (int j = 0; j < window - 1; j++) am += x[i + j];
            am /= window - 1;
            for (int j = 1; j < window; j++) bm += x[i + j];
            bm /= window - 1;
            double num = 0, da = 0, db = 0;
            for (int j = 0; j < window - 1; j++)
            {
                double a = x[i + j] - am, b = x[i + j + 1] - bm;
                num += a * b; da += a * a; db += b * b;
            }
            double den = Math.Sqrt(da * db);
            out_[i] = den == 0.0 ? double.NaN : num / den;
        }
        return out_;
    }

    /// <summary>Fonction d'erreur erf(x) par serie entiere exacte.
    /// `System.Math.Erf` n'existe pas dans le BCL de ce noyau (.NET Interactive) :
    /// on implemente la serie plutot que de dependre d'un TFM plus recent.
    /// erf(x) = (2/sqrt(pi)) * somme_k (-1)^k x^(2k+1) / (k! (2k+1)) ;
    /// recurrence term_k = term_{k-1} * (-x^2) * (2k-1) / (k (2k+1)).
    /// Convergence en une trentaine de termes pour |x| &lt;= 4 (ici |z| ~ 2-2.5).</summary>
    public static double Erf(double x)
    {
        double signe = x < 0.0 ? -1.0 : 1.0;
        double ax = Math.Abs(x);
        double terme = ax;
        double somme = terme;
        for (int k = 1; k < 80; k++)
        {
            terme *= -ax * ax * (2 * k - 1) / (k * (2 * k + 1));
            somme += terme;
            if (Math.Abs(terme) < 1e-17 * Math.Abs(somme)) break;
        }
        return signe * somme * 2.0 / Math.Sqrt(Math.PI);
    }

    /// <summary>Fonction d'erreur complementaire erfc(x). Dans le domaine valide
    /// de la serie Erf (|x| <= 4), conserve le calcul historique ; dans les queues,
    /// l'approximation Numerical Recipes evite la cancellation de 1 - erf(x).</summary>
    public static double Erfc(double x)
    {
        if (Math.Abs(x) <= 4.0) return 1.0 - Erf(x);

        double z = Math.Abs(x);
        double t = 1.0 / (1.0 + 0.5 * z);
        double ans = t * Math.Exp(-z * z - 1.26551223 + t * (1.00002368 + t *
            (0.37409196 + t * (0.09678418 + t * (-0.18628806 + t *
            (0.27886807 + t * (-1.13520398 + t * (1.48851587 + t *
            (-0.82215223 + t * 0.17087277)))))))));
        return x < 0.0 ? 2.0 - ans : ans;
    }

    /// <summary>tau-a de Kendall et sa p-value (approx. normale), port exact du
    /// module source (egalites comptees comme non-concordantes).</summary>
    public static (double Tau, double P) KendallTau(double[] x, double[] y)
    {
        int n = x.Length;
        if (n < 3) return (double.NaN, double.NaN);
        int c = 0, d = 0;
        for (int i = 0; i < n - 1; i++)
        {
            double sx = x[i], sy = y[i];
            for (int j = i + 1; j < n; j++)
            {
                double px = Math.Sign(x[j] - sx), py = Math.Sign(y[j] - sy);
                double prod = px * py;
                if (prod > 0) c++;
                else if (prod < 0) d++;
            }
        }
        double tau = (c - d) / (0.5 * n * (n - 1));
        double z = 3.0 * tau * Math.Sqrt(n * (n - 1)) / Math.Sqrt(2.0 * (2 * n + 5));
        double p = Erfc(Math.Abs(z) / Math.Sqrt(2.0));
        return (tau, p);
    }

    /// <summary>Premier indice ou |x - baseline| <= tol ; null si jamais.</summary>
    public static int? RecoveryTime(double[] traj, double baseline, double tol)
    {
        for (int i = 0; i < traj.Length; i++)
            if (Math.Abs(traj[i] - baseline) <= tol) return i;
        return null;
    }

    public record EwsSummaryOut(double[] Variance, double[] Ar1, int[] Index,
        double TauVar, double PVar, double TauAr1, double PAr1);

    /// <summary>Chaine complete : thin -> detrend -> indicateurs roulants ->
    /// tendance (port de ews_summary).</summary>
    public static EwsSummaryOut EwsSummary(double[] x, int window,
        int thinFactor = 1, double detrendSigma = 0.0)
    {
        double[] s = Thin(x, thinFactor);
        if (detrendSigma > 0) s = Detrend(s, detrendSigma);
        double[] variance = RollingVariance(s, window);
        double[] ar1 = RollingLag1Autocorr(s, window);
        int half = window / 2;
        var index = new int[variance.Length];
        for (int i = 0; i < variance.Length; i++) index[i] = i + half;
        double[] idx = index.Select(v => (double)v).ToArray();
        var (tauVar, pVar) = KendallTau(idx, variance);
        var (tauAr1, pAr1) = KendallTau(idx, ar1);
        return new EwsSummaryOut(variance, ar1, index, tauVar, pVar, tauAr1, pAr1);
    }
}

// --------------------------------------------------------------------------- #
//  Helpers statistiques (linspace, variance, spearman)
// --------------------------------------------------------------------------- #
public static class Stats
{
    public static double[] Linspace(double a, double b, int n)
    {
        var out_ = new double[n];
        for (int i = 0; i < n; i++) out_[i] = a + (b - a) * i / (n - 1);
        return out_;
    }

    /// <summary>Variance populationnelle (ddof=0, comme ndarray.var()).</summary>
    public static double Variance(double[] x)
    {
        double m = x.Average();
        double v = 0;
        foreach (double v_ in x) { double d = v_ - m; v += d * d; }
        return v / x.Length;
    }

    /// <summary>Correlation de Spearman (rangs moyens aux ex aequo, comme
    /// scipy.stats.spearmanr) : Pearson applique aux rangs.</summary>
    public static double SpearmanR(double[] a, double[] b)
    {
        return Pearson(Ranks(a), Ranks(b));
    }

    private static double[] Ranks(double[] x)
    {
        int n = x.Length;
        var order = Enumerable.Range(0, n).OrderBy(i => x[i]).ToArray();
        var ranks = new double[n];
        int i = 0;
        while (i < n)
        {
            int j = i;
            while (j + 1 < n && x[order[j + 1]] == x[order[i]]) j++;
            double avg = (i + j) / 2.0 + 1.0; // rangs 1-base, moyenne sur ex aequo
            for (int k = i; k <= j; k++) ranks[order[k]] = avg;
            i = j + 1;
        }
        return ranks;
    }

    private static double Pearson(double[] a, double[] b)
    {
        int n = a.Length;
        double ma = a.Average(), mb = b.Average();
        double num = 0, da = 0, db = 0;
        for (int i = 0; i < n; i++)
        {
            double x = a[i] - ma, y = b[i] - mb;
            num += x * y; da += x * x; db += y * y;
        }
        double den = Math.Sqrt(da * db);
        return den == 0.0 ? double.NaN : num / den;
    }
}

// --------------------------------------------------------------------------- #
//  Assertions executables sur les valeurs de la source Python
// --------------------------------------------------------------------------- #
public static class MayVerif
{
    public static void ExigerProche(string nom, double valeur, double attendu, double tol)
    {
        if (double.IsNaN(valeur) || Math.Abs(valeur - attendu) > tol)
            throw new Exception($"MayVerif ECHOUE : {nom} = {valeur:R} (attendu {attendu:R} +- {tol:R})");
        Console.WriteLine($"[verif] {nom} = {valeur:R}   (attendu {attendu:R} +- {tol:R})   OK");
    }
}
