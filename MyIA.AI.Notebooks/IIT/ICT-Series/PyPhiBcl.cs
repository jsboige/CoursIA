// SPDX-License-Identifier: GPL-3.0-or-later
// Portage de PyPhi 1.2.0 (c) 2014-2019 William GP Mayner : oeuvre derivee,
// elle garde la licence de PyPhi (GPL version 3 ou ulterieure).
#nullable enable
// ---------------------------------------------------------------------------
//  PyPhiBcl.cs — moteur PyPhi 1.2.0 en BCL, partage par les jumeaux C# de
//  la serie ICT.
//
//  Provenance : ce moteur est celui du jumeau C# de ICT-02-PhiTrajectories
//  (ICT-02-PhiTrajectories-CSharp.ipynb, cellule de mise en place) ; il en est
//  extrait SANS modification de l'algorithme, pour etre charge par
//  `#load "PyPhiBcl.cs"` depuis plusieurs carnets sans duplication.
//
//  L'algorithme du moteur reprend celui de PyPhi 1.2.0 : TPM state-by-node et
//  indexation little-endian (noeud i = bit i), cm par defaut tout connecte,
//  MIC/MIE par partition minimale d'information (bipartitions, type 'BI'),
//  distance EMD sur la matrice de Hamming, EMD d'effet par marginales,
//  CES, ces_distance, et SIA par coupes directionnelles.
//
//  Contenu :
//  1. le moteur Phi — reimplementation BCL de PyPhi 1.2.0 (IIT 3.0, big-phi) ;
//  2. les helpers de formatage (repr compatible avec la source Python) ;
//  3. les tolerances nommees et les assertions executables.
//
//  Zero dependance : BCL seule (aucun NuGet, aucun reseau).
// ---------------------------------------------------------------------------
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text;

/// <summary>Culture invariante epinglee : le point decimal des sorties ne depend pas
/// de la machine. L'initialiseur de module s'execute au chargement du fichier
/// (un fichier charge par `#load` ne doit pas porter d'instruction de niveau
/// superieur).</summary>
public static class CultureGlobale
{
    [System.Runtime.CompilerServices.ModuleInitializer]
    public static void Epingler()
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        CultureInfo.DefaultThreadCurrentUICulture = CultureInfo.InvariantCulture;
    }
}

/// <summary>Sens de la direction d'un repertoire (cause ou effet).</summary>
public enum Dir { Cause, Effect }

/// <summary>Distribution sur un purview (indices globaux de noeuds, croissants).</summary>
public sealed class Rep
{
    public readonly int[] P;    // noeuds du purview, croissants
    public readonly double[] V; // valeurs ; index little-endian sur P

    public Rep(int[] p, double[] v) { P = p; V = v; }
}

/// <summary>Une partition mecanisme/purview (une des deux moities).</summary>
public sealed class Part
{
    public readonly int[] Mech;
    public readonly int[] Puv;
    public Part(int[] m, int[] p) { Mech = m; Puv = p; }
}

/// <summary>Analyse d'irreducibilite d'un repertoire (MIP/MIC/MIE).</summary>
public sealed class Ria
{
    public double Phi;
    public Dir Direction;
    public int[] Mech;
    public int[] Puv;
    public Part[]? Partition;   // null quand le MIP n'est pas defini
    public Rep? Repertoire;     // null quand le purview est vide
    public Rep? Partitioned;    // null quand le MIP n'est pas defini

    public Ria(double phi, Dir d, int[] m, int[] p, Part[]? part, Rep? rep, Rep? prep)
    {
        Phi = phi; Direction = d; Mech = m; Puv = p;
        Partition = part; Repertoire = rep; Partitioned = prep;
    }
}

/// <summary>Un concept : un mecanisme, son MIC et son MIE.</summary>
public sealed class Concept
{
    public int[] Mech;
    public Ria Cause;
    public Ria Effect;
    public Sub Subsystem;
    public double Phi => Math.Min(Cause.Phi, Effect.Phi);
    public int[] CausePurview => Cause.Puv;
    public int[] EffectPurview => Effect.Puv;

    public Concept(int[] mech, Ria cause, Ria effect, Sub sub)
    {
        Mech = mech; Cause = cause; Effect = effect; Subsystem = sub;
    }
}

/// <summary>Le reseau : TPM state-by-node et matrice de connectivite.</summary>
public sealed class Net
{
    public readonly int N;            // nombre de noeuds
    public readonly double[][] Tpm;    // Tpm[etat][noeud] = P(noeud ON | etat)
    public readonly int[,] Cm;         // Cm[i, j] = 1 <=> i -> j
    public readonly string[] Labels;   // etiquette de chaque noeud (node_labels de PyPhi)
    public readonly bool CmParDefaut;  // cm non fournie : la matrice pleine de PyPhi (np.ones, flottante)

    /// <summary>Sans cm, tous les noeuds sont connectes a tous (convention de PyPhi.Network).</summary>
    public Net(double[][] tpm, int[,]? cm = null, string[]? labels = null)
    {
        N = tpm[0].Length;
        Tpm = tpm;
        CmParDefaut = cm is null;
        Cm = cm ?? AllOnes(N);
        Labels = labels ?? Enumerable.Range(0, N).Select(i => i.ToString()).ToArray();
    }

    public static int[,] AllOnes(int n)
    {
        var m = new int[n, n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++) m[i, j] = 1;
        return m;
    }

    /// <summary>Index little-endian d'un etat (noeud i = bit i).</summary>
    public static int StateIndex(int[] state)
    {
        int s = 0;
        for (int i = 0; i < state.Length; i++) if (state[i] == 1) s |= 1 << i;
        return s;
    }
}

/// <summary>Un sous-systeme : le reseau, un etat, et une cm (eventuellement coupee).</summary>
public sealed class Sub
{
    public readonly Net Net;
    public readonly int[] State;    // etat du reseau complet
    public readonly int N;
    public readonly int[,] Cm;      // cm apres application de la coupe
    public readonly int[] Nodes;    // noeuds du sous-systeme (croissants)
    public readonly Dictionary<int, int[]> Inputs;    // parents de chaque noeud
    public readonly Dictionary<int, double[]> NodeOn; // P(noeud ON | parents), little-endian
    public readonly int[] BackgroundState; // etat de FOND (noeuds externes conditionnes)

    /// <summary>Le sous-systeme dans l'etat `state`, sur les noeuds `nodes`.
    ///
    /// `backgroundState` (optionnel) est l'etat de FOND auquel les noeuds
    /// externes au sous-systeme sont conditionnes ; par defaut, c'est l'etat
    /// du sous-systeme lui-meme (comportement de PyPhi pour un sous-systeme
    /// ordinaire). `pyphi.actual` construit ses deux systemes (cause et effet)
    /// conditionnes sur l'etat ANTERIEUR puis bascule l'un d'eux sur l'etat
    /// posterieur : il faut donc pouvoir dissocier les deux etats.
    /// </summary>
    public Sub(Net net, int[] state, int[,] cm, int[] nodes, int[]? backgroundState = null)
    {
        Net = net; State = state; N = net.N; Cm = cm; Nodes = nodes;
        var fond = backgroundState ?? state;
        BackgroundState = fond;
        Inputs = new Dictionary<int, int[]>();
        NodeOn = new Dictionary<int, double[]>();
        foreach (int m in Nodes)
        {
            // Parents du noeud dans le sous-systeme.
            var inputs = Nodes.Where(i => cm[i, m] == 1).ToArray();
            Inputs[m] = inputs;
            // Les noeuds du sous-systeme qui ne sont pas parents sont marginalises
            // uniformement ; les noeuds EXTERNES au sous-systeme sont, eux,
            // CONDITIONNES a leur etat courant (PyPhi : condition_tpm).
            var nonInputs = Nodes.Where(i => cm[i, m] == 0).ToArray();
            var externes = Enumerable.Range(0, N).Where(i => !Nodes.Contains(i)).ToArray();
            var vals = new double[1 << inputs.Length];
            for (int p = 0; p < vals.Length; p++)
            {
                double sum = 0;
                for (int a = 0; a < (1 << nonInputs.Length); a++)
                {
                    var st = new int[N];
                    for (int j = 0; j < inputs.Length; j++) st[inputs[j]] = (p >> j) & 1;
                    for (int j = 0; j < nonInputs.Length; j++) st[nonInputs[j]] = (a >> j) & 1;
                    foreach (int e in externes) st[e] = fond[e];
                    sum += net.Tpm[Net.StateIndex(st)][m];
                }
                vals[p] = sum / (1 << nonInputs.Length);
            }
            NodeOn[m] = vals;
        }
    }

    /// <summary>Repertoire de cause ou d'effet d'un mecanisme sur un purview.</summary>
    public Rep Repertoire(Dir dir, int[] mech, int[] pur)
    {
        if (pur.Length == 0) return Phi.ScalarOne;

        if (dir == Dir.Cause)
        {
            // Mecanisme vide : entropie maximale sur le purview.
            if (mech.Length == 0) return Phi.MaxEntropy(pur);
            var purSet = new HashSet<int>(pur);
            Rep? prod = null;
            foreach (int m in mech)
            {
                var inputs = Inputs[m];
                var keep = inputs.Where(purSet.Contains).ToArray();
                var drop = inputs.Where(i => !purSet.Contains(i)).ToArray();
                var vals = new double[1 << keep.Length];
                for (int p = 0; p < vals.Length; p++)
                {
                    double sum = 0;
                    for (int a = 0; a < (1 << drop.Length); a++)
                    {
                        int parent = 0;
                        for (int j = 0; j < inputs.Length; j++)
                        {
                            int k = Array.IndexOf(keep, inputs[j]);
                            int s = k >= 0 ? (p >> k) & 1 : (a >> Array.IndexOf(drop, inputs[j])) & 1;
                            if (s == 1) parent |= 1 << j;
                        }
                        double on = NodeOn[m][parent];
                        sum += State[m] == 1 ? on : 1.0 - on;
                    }
                    vals[p] = sum / (1 << drop.Length);
                }
                var single = new Rep(keep, vals);
                prod = prod is null ? single : Phi.Multiply(prod, single);
            }
            // Le joint (ones sur le purview) remplit les dimensions absentes.
            return Phi.Normalize(Phi.On(prod ?? throw new InvalidOperationException("mecanisme vide"), pur));
        }
        else
        {
            Rep? prod = null;
            foreach (int p in pur)
            {
                var inputs = Inputs[p];
                var free = inputs.Where(i => !mech.Contains(i)).ToArray();
                var vals = new double[2];
                for (int sNext = 0; sNext < 2; sNext++)
                {
                    double sum = 0;
                    for (int a = 0; a < (1 << free.Length); a++)
                    {
                        int parent = 0;
                        for (int j = 0; j < inputs.Length; j++)
                        {
                            int k = Array.IndexOf(free, inputs[j]);
                            int s = k >= 0 ? (a >> k) & 1 : State[inputs[j]];
                            if (s == 1) parent |= 1 << j;
                        }
                        double on = NodeOn[p][parent];
                        sum += sNext == 1 ? on : 1.0 - on;
                    }
                    vals[sNext] = sum / (1 << free.Length);
                }
                var single = new Rep(new[] { p }, vals);
                prod = prod is null ? single : Phi.Multiply(prod, single);
            }
            // Pas de normalisation : le produit de conditionnelles est deja une distribution.
            return prod ?? throw new InvalidOperationException("purview vide");
        }
    }

    /// <summary>Repertoire null (purview vide) : multiplicite neutre.</summary>
    public Rep NullRep => Phi.ScalarOne;

    // -----------------------------------------------------------------
    //  Partitions
    // -----------------------------------------------------------------

    /// <summary>Bipartitions non dirigees (premiere moitie = groupe des bits a 1).</summary>
    public static List<(int[], int[])> Bipartitions(int[] seq)
    {
        var res = new List<(int[], int[])>();
        int n = seq.Length;
        if (n <= 0) return res;
        for (int i = 0; i < (1 << (n - 1)); i++)
        {
            var p0 = new List<int>(); var p1 = new List<int>();
            for (int k = 0; k < n; k++)
            {
                if (((i >> k) & 1) == 1) p0.Add(seq[k]); else p1.Add(seq[k]);
            }
            res.Add((p0.ToArray(), p1.ToArray()));
        }
        return res;
    }

    /// <summary>Bipartitions dirigees (ordre de PyPhi).</summary>
    public static List<(int[], int[])> DirectedBipartitions(int[] seq)
    {
        var b = Bipartitions(seq);
        var res = new List<(int[], int[])>(b);
        for (int i = b.Count - 1; i >= 0; i--) res.Add((b[i].Item2, b[i].Item1));
        return res;
    }

    /// <summary>Toutes les partitions mecanisme/purview (type 'BI' de PyPhi).</summary>
    public static List<Part[]> MipBipartitions(int[] mech, int[] pur)
    {
        var res = new List<Part[]>();
        foreach (var n in Bipartitions(mech))
            foreach (var d in DirectedBipartitions(pur))
                if ((n.Item1.Length > 0 || d.Item1.Length > 0) &&
                    (n.Item2.Length > 0 || d.Item2.Length > 0))
                    res.Add(new[] { new Part(n.Item1, d.Item1), new Part(n.Item2, d.Item2) });
        return res;
    }

    /// <summary>Ensemble des sous-ensembles (ordre de itertools.combinations).</summary>
    public static List<int[]> Powerset(int[] items)
    {
        var res = new List<int[]>();
        for (int r = 0; r <= items.Length; r++)
            foreach (var c in Combinations(items, r)) res.Add(c);
        return res;
    }

    public static IEnumerable<int[]> Combinations(int[] items, int r)
    {
        if (r == 0) { yield return new int[0]; yield break; }
        int[] idx = new int[r];
        for (int i = 0; i < r; i++) idx[i] = i;
        while (true)
        {
            yield return idx.Select(k => items[k]).ToArray();
            int i = r - 1;
            while (i >= 0 && idx[i] == items.Length - r + i) i--;
            if (i < 0) yield break;
            idx[i]++;
            for (int j = i + 1; j < r; j++) idx[j] = idx[j - 1] + 1;
        }
    }
}

/// <summary>Moteur Phi : reimplementation BCL de l'algorithme de PyPhi 1.2.0.</summary>
public static class Phi
{
    public const int Precision = 6;

    // -----------------------------------------------------------------
    //  Repertoires : operations
    // -----------------------------------------------------------------

    /// <summary>Repertoire vide (purview vide) : element neutre des produits.</summary>
    public static Rep ScalarOne => new Rep(new int[0], new double[] { 1.0 });

    /// <summary>Valeurs d'un repertoire reindexees sur un purview cible.</summary>
    public static double[] Broadcast(Rep r, int[] target)
    {
        var res = new double[1 << target.Length];
        var pos = new Dictionary<int, int>();
        for (int j = 0; j < target.Length; j++) pos[target[j]] = j;
        for (int idx = 0; idx < res.Length; idx++)
        {
            int sub = 0;
            for (int j = 0; j < r.P.Length; j++)
                if (((idx >> pos[r.P[j]]) & 1) == 1) sub |= 1 << j;
            res[idx] = r.V[sub];
        }
        return res;
    }

    /// <summary>Un repertoire reindexe sur un purview qui le contient.</summary>
    public static Rep On(Rep r, int[] pur) => new Rep(pur, Broadcast(r, pur));

    public static Rep Multiply(Rep a, Rep b)
    {
        var u = a.P.Concat(b.P).Distinct().OrderBy(x => x).ToArray();
        var av = Broadcast(a, u); var bv = Broadcast(b, u);
        var res = new double[1 << u.Length];
        for (int i = 0; i < res.Length; i++) res[i] = av[i] * bv[i];
        return new Rep(u, res);
    }

    /// <summary>Somme dans l'ordre de numpy (somme par paires, pour 8 elements ou plus).</summary>
    public static double NpSum(double[] a)
    {
        int n = a.Length;
        if (n < 8)
        {
            double s = 0;
            for (int i = 0; i < n; i++) s += a[i];
            return s;
        }
        double r0 = a[0], r1 = a[1], r2 = a[2], r3 = a[3];
        double r4 = a[4], r5 = a[5], r6 = a[6], r7 = a[7];
        int i8 = 8;
        for (; i8 < n - (n % 8); i8 += 8)
        {
            r0 += a[i8]; r1 += a[i8 + 1]; r2 += a[i8 + 2]; r3 += a[i8 + 3];
            r4 += a[i8 + 4]; r5 += a[i8 + 5]; r6 += a[i8 + 6]; r7 += a[i8 + 7];
        }
        double res = ((r0 + r1) + (r2 + r3)) + ((r4 + r5) + (r6 + r7));
        for (; i8 < n; i8++) res += a[i8];
        return res;
    }

    /// <summary>Normalisation (une somme nulle laisse le repertoire intact).</summary>
    public static Rep Normalize(Rep r)
    {
        double s = NpSum(r.V);
        if (s == 0) return r;
        var v = new double[r.V.Length];
        for (int i = 0; i < v.Length; i++) v[i] = r.V[i] / s;
        return new Rep(r.P, v);
    }

    /// <summary>Entropie maximale sur un purview.</summary>
    public static Rep MaxEntropy(int[] pur)
    {
        var v = new double[1 << pur.Length];
        for (int i = 0; i < v.Length; i++) v[i] = 1.0 / v.Length;
        return new Rep(pur, v);
    }

    /// <summary>Probabilite marginale que le noeud global soit OFF.</summary>
    public static double MarginalZero(Rep r, int node)
    {
        int pos = Array.IndexOf(r.P, node);
        if (pos < 0) return NpSum(r.V);
        double s = 0;
        for (int idx = 0; idx < r.V.Length; idx++)
            if (((idx >> pos) & 1) == 0) s += r.V[idx];
        return s;
    }

    // -----------------------------------------------------------------
    //  Distances
    // -----------------------------------------------------------------

    /// <summary>EMD de transport entre deux distributions (couts donnes).
    ///
    /// Le portage reproduit la semantique de `pyemd`, la brique utilisee par
    /// PyPhi 1.2.0 pour toutes ses distances :
    /// 1. pre-flow de la diagonale (la masse commune reste sur place) ;
    /// 2. quantification entiere des masses et de la matrice de couts
    ///    (facteur 1e6, arrondi au plus proche) ;
    /// 3. probleme de transport entier resolu par flot de cout minimal, les
    ///    aretes de cout maximal etant traitees comme interdites ;
    /// 4. renormalisation par les deux facteurs, puis penalite de la masse en
    ///    exces au cout maximal de la matrice.</summary>
    public static double Emd(double[] d1, double[] d2, double[,] cost)
    {
        int n = d1.Length;
        double maxC = cost[0, 0];
        double sumP = 0, sumQ = 0;
        for (int i = 0; i < n; i++)
        {
            sumP += d1[i];
            sumQ += d2[i];
            for (int j = 0; j < n; j++)
                if (cost[i, j] > maxC) maxC = cost[i, j];
        }
        double minSum = Math.Min(sumP, sumQ);
        double maxSum = Math.Max(sumP, sumQ);
        if (maxSum <= 0 || maxC <= 0) return 0.0;

        const double mult = 1e6;
        double pqNorm = mult / maxSum;
        double cNorm = mult / maxC;

        // Pre-flow de la diagonale.
        var p = new double[n];
        var q = new double[n];
        for (int i = 0; i < n; i++)
        {
            p[i] = d1[i];
            q[i] = d2[i];
            if (p[i] < q[i]) { q[i] -= p[i]; p[i] = 0; }
            else { p[i] -= q[i]; q[i] = 0; }
        }

        // Quantification entiere.
        var ip = new long[n];
        var iq = new long[n];
        for (int i = 0; i < n; i++)
        {
            ip[i] = (long)Math.Floor(p[i] * pqNorm + 0.5);
            iq[i] = (long)Math.Floor(q[i] * pqNorm + 0.5);
        }
        var ic = new long[n, n];
        long maxIc = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
            {
                ic[i, j] = (long)Math.Floor(cost[i, j] * cNorm + 0.5);
                if (ic[i, j] > maxIc) maxIc = ic[i, j];
            }

        double dist = TransportEntier(ip, iq, ic, maxIc);
        dist = dist / pqNorm / cNorm;
        dist += (maxSum - minSum) * maxC;
        return dist;
    }

    /// <summary>Probleme de transport entier : la masse `ip` est expediee vers
    /// la masse `iq` sur la matrice de couts entiers `ic`.
    ///
    /// Les aretes de cout maximal sont interdites (pyemd les traite comme
    /// « a l'infini »). Le surplus de masse est absorbe par un noeud seuil
    /// gratuit, et une demande non servie est penalisee au cout maximal.</summary>
    private static double TransportEntier(long[] ip, long[] iq, long[,] ic, long maxIc)
    {
        int n = ip.Length;
        long sumP = 0, sumQ = 0;
        for (int i = 0; i < n; i++) { sumP += ip[i]; sumQ += iq[i]; }
        // Le fournisseur doit porter la masse la plus lourde.
        bool inverser = sumQ > sumP;
        long[] src = inverser ? iq : ip;
        long[] dst = inverser ? ip : iq;
        var cc = new long[n, n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                cc[i, j] = inverser ? ic[j, i] : ic[i, j];
        long ecart = Math.Abs(sumP - sumQ);

        int seuil = 2 * n;      // noeud seuil : absorbe le surplus
        int art = 2 * n + 1;    // noeud artificiel : liaison universelle, cout maximal + 1
        int S = 2 * n + 2;      // source du flot
        int T = 2 * n + 3;      // puits du flot
        int V = 2 * n + 4;
        var g = new List<Edge>[V];
        for (int i = 0; i < V; i++) g[i] = new List<Edge>();
        Action<int, int, double, double> add = (u, v, cap, c) =>
        {
            var a = new Edge { To = v, Rev = g[v].Count, Cap = cap, Cost = c };
            var b = new Edge { To = u, Rev = g[u].Count, Cap = 0, Cost = -c };
            g[u].Add(a); g[v].Add(b);
        };
        const double inf = 1e18;

        double total = 0;
        for (int i = 0; i < n; i++)
        {
            if (src[i] > 0) { add(S, i, src[i], 0); total += src[i]; }
            if (dst[i] > 0) add(n + i, T, dst[i], 0);
            for (int j = 0; j < n; j++)
                if (cc[i, j] != maxIc) add(i, n + j, inf, cc[i, j]);
            add(i, seuil, inf, 0);
            add(i, art, inf, maxIc + 1);
        }
        for (int j = 0; j < n; j++)
        {
            add(seuil, n + j, inf, maxIc);
            add(art, j, inf, maxIc + 1);
            add(art, n + j, inf, maxIc + 1);
        }
        add(art, seuil, inf, maxIc + 1);
        if (ecart > 0) add(seuil, T, ecart, 0);

        return FlotCoutMinimal(V, g, S, T, total);
    }

    /// <summary>Flot de cout minimal : envoie `total` unites de `S` vers `T`
    /// par plus courts chemins successifs (Bellman-Ford sur le graphe residuel).</summary>
    private static double FlotCoutMinimal(int V, List<Edge>[] g, int S, int T, double total)
    {
        double flow = 0, cost0 = 0;
        const double eps = 1e-12;

        while (flow < total - eps)
        {
            var dist = new double[V];
            for (int i = 0; i < V; i++) dist[i] = double.MaxValue;
            var prevV = new int[V];
            var prevE = new int[V];
            for (int i = 0; i < V; i++) prevV[i] = -1;
            dist[S] = 0;
            var queue = new Queue<int>();
            var inQueue = new bool[V];
            queue.Enqueue(S); inQueue[S] = true;
            while (queue.Count > 0)
            {
                int u = queue.Dequeue(); inQueue[u] = false;
                for (int e = 0; e < g[u].Count; e++)
                {
                    var ed = g[u][e];
                    if (ed.Cap <= eps) continue;
                    if (dist[u] + ed.Cost < dist[ed.To] - 1e-15)
                    {
                        dist[ed.To] = dist[u] + ed.Cost;
                        prevV[ed.To] = u; prevE[ed.To] = e;
                        if (!inQueue[ed.To]) { queue.Enqueue(ed.To); inQueue[ed.To] = true; }
                    }
                }
            }
            if (prevV[T] < 0) break;
            double delta = double.MaxValue;
            for (int v = T; v != S; v = prevV[v]) delta = Math.Min(delta, g[prevV[v]][prevE[v]].Cap);
            for (int v = T; v != S; v = prevV[v])
            {
                var ed = g[prevV[v]][prevE[v]];
                ed.Cap -= delta;
                g[v][ed.Rev].Cap += delta;
                cost0 += delta * ed.Cost;
            }
            flow += delta;
        }
        return cost0;
    }

    private sealed class Edge
    {
        public int To; public int Rev; public double Cap; public double Cost;
    }

    /// <summary>EMD de Hamming : cout = nombre de bits differents entre deux etats (matrice pre-calculee de PyPhi).</summary>
    public static double HammingEmd(Rep a, Rep b)
    {
        int k = a.P.Length;
        if (k == 0) return 0.0;
        int n = 1 << k;
        var cost = new double[n, n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                cost[i, j] = BitOperations.PopCount((uint)(i ^ j));
        return Emd(a.V, b.V, cost);
    }

    /// <summary>EMD d'effet : somme des ecarts de marginales.</summary>
    public static double EffectEmd(Rep a, Rep b, int N)
    {
        double s = 0;
        for (int i = 0; i < N; i++) s += Math.Abs(MarginalZero(a, i) - MarginalZero(b, i));
        return s;
    }

    /// <summary>Puissances de dix exactes en double, comme 10.0 ** d de numpy.</summary>
    private static readonly double[] PuissancesDix =
        { 1e0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17 };

    /// <summary>Arrondi de Python sur un float : round(x, d) sur la valeur binaire exacte.
    ///
    /// Au plus proche, au pair en cas d'egalite decimale exacte de la valeur binaire.
    /// Dans la reference, c'est l'arrondi des valeurs `float` de Python : la distance
    /// EMD de cause (pyemd rend un float), et l'affichage de la source (`:.4f`, `round(x, 3)`).</summary>
    public static double ArrondiPython(double x, int decimales)
    {
        if (!double.IsFinite(x) || x == 0) return x;
        long bits = BitConverter.DoubleToInt64Bits(x);
        int signe = bits < 0 ? -1 : 1;
        long mantisseBrute = bits & 0xFFFFFFFFFFFFFL;
        int exposantBrut = (int)((bits >> 52) & 0x7FF);
        BigInteger mantisse;
        int exposant;
        if (exposantBrut == 0) { mantisse = mantisseBrute; exposant = -1074; }
        else { mantisse = mantisseBrute | (1L << 52); exposant = exposantBrut - 1075; }

        // |x| * 10^d = mantisse * 10^d * 2^exposant : quotient et reste entiers exacts.
        BigInteger numerateur = mantisse * BigInteger.Pow(10, decimales);
        BigInteger quotient;
        if (exposant >= 0)
        {
            quotient = numerateur << exposant;
        }
        else
        {
            BigInteger diviseur = BigInteger.One << (-exposant);
            quotient = BigInteger.DivRem(numerateur, diviseur, out BigInteger reste);
            int comparaison = (reste << 1).CompareTo(diviseur);
            if (comparaison > 0 || (comparaison == 0 && !quotient.IsEven)) quotient += 1;
        }
        return signe * (double)quotient / PuissancesDix[decimales];
    }

    /// <summary>Arrondi de numpy sur un float64 : rint(x * 10^d) / 10^d.
    ///
    /// Mesure sur 812 000 valeurs (numpy 1.26.4, d = 0..8) : aucun ecart avec
    /// np.float64.__round__. Il ne differe de l'arrondi de Python que sur une egalite
    /// decimale approchee : 0.1875 + 0.333333 * 1.5 + 1.625 vaut 2.3124995 (binaire,
    /// juste sous le milieu) et donne 2.3125 ici, 2.312499 avec l'arrondi de Python.
    /// Dans la reference, c'est l'arrondi des valeurs numpy.float64 : la distance EMD
    /// d'effet et la distance entre structures cause-effet.</summary>
    public static double ArrondiNumpy(double x, int decimales)
    {
        double p = PuissancesDix[decimales];
        return Math.Round(x * p, MidpointRounding.ToEven) / p;
    }

    /// <summary>Distance directionnelle (arrondie a la precision de PyPhi).
    ///
    /// Cause : l'EMD de Hamming (pyemd rend un float Python, arrondi de Python).
    /// Effet : la somme des ecarts de marginales (un numpy.float64, arrondi de numpy).</summary>
    public static double DirectionalEmd(Dir dir, Rep a, Rep b, int N)
    {
        double v = dir == Dir.Cause ? HammingEmd(a, b) : EffectEmd(a, b, N);
        return dir == Dir.Cause ? ArrondiPython(v, Precision) : ArrondiNumpy(v, Precision);
    }

    /// <summary>Distance de repertoires de systeme (mesure 'EMD' de PyPhi).</summary>
    public static double SystemRepertoireDistance(Rep a, Rep b) => HammingEmd(a, b);

    // -----------------------------------------------------------------
    //  Connectivite
    // -----------------------------------------------------------------

    /// <summary>Test de reducibilite par bloc (PyPhi connectivity.block_reducible).</summary>
    public static bool BlockReducible(int[,] cm, int[] n1, int[] n2)
    {
        if (n1.Length == 0 || n2.Length == 0) return true;
        int rows = n1.Length, cols = n2.Length;
        var sub = new int[rows, cols];
        for (int i = 0; i < rows; i++)
            for (int j = 0; j < cols; j++) sub[i, j] = cm[n1[i], n2[j]];
        for (int i = 0; i < rows; i++) { int s = 0; for (int j = 0; j < cols; j++) s += sub[i, j]; if (s == 0) return true; }
        for (int j = 0; j < cols; j++) { int s = 0; for (int i = 0; i < rows; i++) s += sub[i, j]; if (s == 0) return true; }
        if (rows > 1 && cols > 1) return BlockCm(sub);
        return false;
    }

    /// <summary>Detecte une cm en blocs (PyPhi connectivity.block_cm).</summary>
    public static bool BlockCm(int[,] cm)
    {
        int rows = cm.GetLength(0), cols = cm.GetLength(1);
        var rowSum = new int[rows]; var colSum = new int[cols];
        for (int i = 0; i < rows; i++)
            for (int j = 0; j < cols; j++) { rowSum[i] += cm[i, j]; colSum[j] += cm[i, j]; }
        if (rowSum.Any(s => s == 0)) return true;
        if (rowSum.All(s => s == 1)) return true;

        var outputs = Enumerable.Range(0, cols).ToList();
        var sources = new List<int> { Array.IndexOf(rowSum, rowSum.Max()) };
        List<int> sinks = OutputsOf(cm, sources);
        List<int> sinkInputs = InputsTo(cm, sinks);

        for (int guard = 0; guard < 1000; guard++)
        {
            if (sinkInputs.SequenceEqual(sources)) return true;
            sources = sinkInputs;
            sinks = OutputsOf(cm, sources);
            sinkInputs = InputsTo(cm, sinks);
            if (sinks.SequenceEqual(outputs)) return false;
        }
        return false;
    }

    private static List<int> OutputsOf(int[,] cm, List<int> nodes)
    {
        var res = new List<int>();
        for (int j = 0; j < cm.GetLength(1); j++)
        {
            int s = 0;
            foreach (int i in nodes) s += cm[i, j];
            if (s > 0) res.Add(j);
        }
        return res;
    }

    private static List<int> InputsTo(int[,] cm, List<int> nodes)
    {
        var res = new List<int>();
        for (int i = 0; i < cm.GetLength(0); i++)
        {
            int s = 0;
            foreach (int j in nodes) s += cm[i, j];
            if (s > 0) res.Add(i);
        }
        return res;
    }

    /// <summary>Connectivite forte (composantes fortement connectees).</summary>
    public static bool IsStrong(int[,] cm, int[] nodes)
    {
        int n = nodes.Length;
        var adj = new List<int>[n];
        for (int i = 0; i < n; i++)
        {
            adj[i] = new List<int>();
            for (int j = 0; j < n; j++)
                if (cm[nodes[i], nodes[j]] != 0) adj[i].Add(j);
        }
        // Algorithme de Tarjan.
        var idx = new int[n]; var low = new int[n]; var onStack = new bool[n];
        for (int i = 0; i < n; i++) { idx[i] = -1; low[i] = -1; }
        var stack = new Stack<int>(); int counter = 0; int comps = 0;
        void StrongConnect(int v)
        {
            idx[v] = low[v] = counter++;
            stack.Push(v); onStack[v] = true;
            foreach (int w in adj[v])
            {
                if (idx[w] < 0) { StrongConnect(w); low[v] = Math.Min(low[v], low[w]); }
                else if (onStack[w]) low[v] = Math.Min(low[v], idx[w]);
            }
            if (low[v] == idx[v])
            {
                comps++;
                int w;
                do { w = stack.Pop(); onStack[w] = false; } while (w != v);
            }
        }
        for (int v = 0; v < n; v++) if (idx[v] < 0) StrongConnect(v);
        return comps < 2;
    }

    // -----------------------------------------------------------------
    //  MIP, MIC, MIE
    // -----------------------------------------------------------------

    /// <summary>Partition minimale d'information (PyPhi find_mip).</summary>
    public static Ria FindMip(Sub sub, Dir dir, int[] mech, int[] pur)
    {
        if (pur.Length == 0)
            return new Ria(0.0, dir, mech, pur, null, null, null);

        var rep = sub.Repertoire(dir, mech, pur);
        // Etat inatteignable : la repertoire de cause est nulle.
        if (dir == Dir.Cause && rep.V.All(x => x == 0))
            return new Ria(0.0, dir, mech, pur, null, rep, null);

        var best = new Ria(double.PositiveInfinity, dir, mech, pur, null, rep, null);
        foreach (var partition in Sub.MipBipartitions(mech, pur))
        {
            var r0 = sub.Repertoire(dir, partition[0].Mech, partition[0].Puv);
            var r1 = sub.Repertoire(dir, partition[1].Mech, partition[1].Puv);
            var partitioned = Multiply(r0, r1);
            double phi = DirectionalEmd(dir, rep, partitioned, sub.N);
            if (phi == 0) return new Ria(0.0, dir, mech, pur, partition, rep, partitioned);
            if (phi < best.Phi) best = new Ria(phi, dir, mech, pur, partition, rep, partitioned);
        }
        return best;
    }

    /// <summary>Purviews candidates d'un mecanisme (filtre reseau puis filtre sous-systeme).</summary>
    public static List<int[]> PotentialPurviews(Sub sub, Dir dir, int[] mech)
    {
        var all = Sub.Powerset(sub.Nodes);
        // Premier filtre : connectivite du reseau complet.
        var filtered = all.Where(p => !BlockReducible(sub.Net.Cm, dir == Dir.Cause ? p : mech,
                                                           dir == Dir.Cause ? mech : p)).ToList();
        // Second filtre : la cm du sous-systeme (coupee) est plus pauvre.
        return filtered.Where(p => !BlockReducible(sub.Cm, dir == Dir.Cause ? p : mech,
                                                          dir == Dir.Cause ? mech : p)).ToList();
    }

    /// <summary>Etat atteignable (PyPhi 1.2.0 : validate.state_reachable).
    ///
    /// Critere pyphi, verbatim : soit `tpm` la TPM du sous-systeme conditionnee
    /// sur l'etat des noeuds externes, `s` l'etat vise ; l'etat est
    /// atteignable s'il existe une ligne `r` du TPM telle que TOUTES les
    /// entrees de `r - s` soient strictement comprises entre -1 et 1 :
    ///
    ///     test = tpm[..., node_indices] - proper_state
    ///     if not any((-1 &lt; test).all(-1) and (test &lt; 1).all(-1)):
    ///         raise StateUnreachableError(state)
    ///
    /// Autrement dit : il existe un etat `sigma` du reseau (libre sur les
    /// dimensions non conditionnees) dont la transition produit, noeud par
    /// noeud, une probabilite qui s'ecarte de MOINS d'une unite de l'etat
    /// vise (`|P - etat| &lt; 1`) -- c'est-a-dire que `sigma` precede l'etat
    /// vise sur tous les noeuds du sous-systeme a la fois. Le predicat n'est
    /// donc PAS « une probabilite strictement entre 0 et 1 » : un noeud ON
    /// admet `P(ON) = 1` (et meme `P(ON) = 0.999`), un noeud OFF admet
    /// `P(ON) = 0` ; seuls sont exclus le cas d'un noeud ON a `P(ON) = 0` et
    /// le cas d'un noeud OFF a `P(ON) = 1`. C'est la MEME transition `sigma`
    /// qui doit satisfaire les conditions de tous les noeuds simultanement.
    ///
    /// Note de fidelite : pyphi leve `StateUnreachableError` depuis
    /// `validate.subsystem` (coupe un systeme) et depuis `actual.Transition`
    /// (systeme de cause). Le port reproduit ce comportement ; il ne renvoie
    /// pas 0 pour Phi.
    /// </summary>
    public static bool StateReachable(Sub sub)
    {
        int n = sub.Net.N;
        var nodes = sub.Nodes;
        // Dimensions libres : tous les noeuds du reseau, moins ceux qui sont
        // conditionnes par l'etat de fond (les noeuds externes au sous-systeme).
        var condonnes = Enumerable.Range(0, n).Where(i => !nodes.Contains(i)).ToArray();
        for (int sigma = 0; sigma < (1 << n); sigma++)
        {
            // On s'interesse au noeud m : pyphi utilise la TPM BRUTE du
            // sous-systeme (conditionnee sur les noeuds externes), SANS
            // marginalisation sur les non-parents. On applique donc la TPM
            // directement a l'etat sigma.
            bool ok = true;
            foreach (int m in nodes)
            {
                var st = new int[n];
                for (int i = 0; i < n; i++) st[i] = (sigma >> i) & 1;
                foreach (int e in condonnes) st[e] = sub.BackgroundState[e];
                double on = sub.Net.Tpm[Net.StateIndex(st)][m];
                // |P(noeud ON) - etat vise| < 1
                if (!(Math.Abs(on - sub.State[m]) < 1.0)) { ok = false; break; }
            }
            if (ok) return true;
        }
        return false;
    }

    /// <summary>MIC ou MIE d'un mecanisme (PyPhi find_mice).</summary>
    public static Ria FindMice(Sub sub, Dir dir, int[] mech)
    {
        var purviews = PotentialPurviews(sub, dir, mech);
        if (purviews.Count == 0) return new Ria(0.0, dir, mech, new int[0], null, null, null);
        Ria best = FindMip(sub, dir, mech, purviews[0]);
        for (int i = 1; i < purviews.Count; i++)
        {
            var cand = FindMip(sub, dir, mech, purviews[i]);
            if (Compare(cand, best) > 0) best = cand;
        }
        return best;
    }

    /// <summary>Ordre de comparaison des RIA (PyPhi order_by, PICK_SMALLEST_PURVIEW = False).</summary>
    private static int Compare(Ria a, Ria b)
    {
        if (a.Phi < b.Phi) return -1;
        if (a.Phi > b.Phi) return 1;
        if (a.Mech.Length != b.Mech.Length) return a.Mech.Length < b.Mech.Length ? -1 : 1;
        if (a.Puv.Length != b.Puv.Length) return a.Puv.Length < b.Puv.Length ? -1 : 1;
        return 0;
    }

    // -----------------------------------------------------------------
    //  Concepts et CES
    // -----------------------------------------------------------------

    public static Concept ConceptOf(Sub sub, int[] mech)
    {
        if (mech.Length == 0) return Phi.NullConcept(sub);
        var cause = FindMice(sub, Dir.Cause, mech);
        var effect = FindMice(sub, Dir.Effect, mech);
        return new Concept(mech, cause, effect, sub);
    }

    /// <summary>Structure cause-effet d'un sous-systeme (concepts de phi &gt; 0).</summary>
    public static List<Concept> Ces(Sub sub, List<int[]> mechanisms)
    {
        var res = new List<Concept>();
        foreach (var m in mechanisms)
        {
            var c = ConceptOf(sub, m);
            if (c.Phi > 0) res.Add(c);
        }
        // Tri de PyPhi : (taille du mecanisme, mecanisme) ; il fixe l'ordre de sommation
        // des distances entre structures cause-effet.
        res.Sort((a, b) =>
        {
            int c = a.Mech.Length.CompareTo(b.Mech.Length);
            if (c != 0) return c;
            for (int i = 0; i < a.Mech.Length; i++)
            {
                c = a.Mech[i].CompareTo(b.Mech[i]);
                if (c != 0) return c;
            }
            return 0;
        });
        return res;
    }

    // -----------------------------------------------------------------
    //  Distance entre concepts et entre CES
    // -----------------------------------------------------------------

    /// <summary>Repertoire de l'analyse, ou repertoire nul si le purview est vide.</summary>
    public static Rep RepertoireOf(Ria ria, Sub sub) => ria.Repertoire ?? sub.NullRep;

    /// <summary>Repertoire cause/effect etendu sur un purview plus grand.</summary>
    public static Rep Expand(Sub sub, Dir dir, Rep rep, int[] newPurview)
    {
        var nonPurview = newPurview.Where(i => !rep.P.Contains(i)).ToArray();
        Rep uc = dir == Dir.Cause ? MaxEntropy(nonPurview) : sub.Repertoire(Dir.Effect, new int[0], nonPurview);
        return Normalize(Multiply(rep, uc));
    }

    /// <summary>Distance de deux concepts dans l'espace des concepts.</summary>
    public static double ConceptDistance(Concept c1, Concept c2)
    {
        var causeP = c1.CausePurview.Concat(c2.CausePurview).Distinct().OrderBy(x => x).ToArray();
        var effectP = c1.EffectPurview.Concat(c2.EffectPurview).Distinct().OrderBy(x => x).ToArray();
        return SystemRepertoireDistance(
                   Expand(c1.Subsystem, Dir.Cause, RepertoireOf(c1.Cause, c1.Subsystem), causeP),
                   Expand(c2.Subsystem, Dir.Cause, RepertoireOf(c2.Cause, c2.Subsystem), causeP))
             + SystemRepertoireDistance(
                   Expand(c1.Subsystem, Dir.Effect, RepertoireOf(c1.Effect, c1.Subsystem), effectP),
                   Expand(c2.Subsystem, Dir.Effect, RepertoireOf(c2.Effect, c2.Subsystem), effectP));
    }

    /// <summary>Egalite au sens EMD entre deux concepts (PyPhi emd_eq).</summary>
    public static bool EmdEq(Concept a, Concept b)
    {
        if (a.Phi != b.Phi) return false;
        if (!a.Mech.SequenceEqual(b.Mech)) return false;
        return RepEq(a.Cause.Repertoire, b.Cause.Repertoire) && RepEq(a.Effect.Repertoire, b.Effect.Repertoire);
    }

    private static bool RepEq(Rep? a, Rep? b)
    {
        if (a is null || b is null) return a is null && b is null;
        if (!a.P.SequenceEqual(b.P)) return false;
        for (int i = 0; i < a.V.Length; i++) if (a.V[i] != b.V[i]) return false;
        return true;
    }

    /// <summary>Distance entre deux structures cause-effet.</summary>
    public static double CesDistance(List<Concept> c1, List<Concept> c2)
    {
        var only1 = c1.Where(a => !c2.Any(b => EmdEq(a, b))).ToList();
        var only2 = c2.Where(b => !c1.Any(a => EmdEq(a, b))).ToList();
        double dist;
        bool sommeNumpy;
        if (only1.Count == 0 || only2.Count == 0) dist = CesDistanceSimple(c1, c2, out sommeNumpy);
        else { dist = CesDistanceEmd(only1, only2); sommeNumpy = false; }
        // L'arrondi final suit le type de la somme dans la reference : un numpy.float64
        // si un seul terme porte le phi d'effet, un float Python sinon (distance EMD).
        return sommeNumpy ? ArrondiNumpy(dist, Precision) : ArrondiPython(dist, Precision);
    }

    /// <summary>Somme des phi des concepts detruits fois leur distance au concept nul.
    ///
    /// `sommeNumpy` dit si, dans la reference, la somme est un numpy.float64 : le phi
    /// d'un concept est celui de son effet lorsque celui-ci est strictement plus petit
    /// que son phi de cause, et il est alors un numpy.float64.</summary>
    private static double CesDistanceSimple(List<Concept> c1, List<Concept> c2, out bool sommeNumpy)
    {
        if (c2.Count > c1.Count) { var t = c1; c1 = c2; c2 = t; }
        double sum = 0;
        sommeNumpy = false;
        foreach (var c in c1.Where(a => !c2.Any(b => EmdEq(a, b))))
        {
            var nullConcept = Phi.NullConcept(c.Subsystem);
            sum += c.Phi * ConceptDistance(c, nullConcept);
            if (c.Effect.Phi < c.Cause.Phi) sommeNumpy = true;
        }
        return sum;
    }

    private static double CesDistanceEmd(List<Concept> only1, List<Concept> only2)
    {
        int N = only1.Count, M = only2.Count;
        var distances = new double[N, M];
        double max = 0;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < M; j++)
            {
                distances[i, j] = ConceptDistance(only1[i], only2[j]);
                if (distances[i, j] > max) max = distances[i, j];
            }
        var toNull = new List<double>();
        foreach (var c in only1) toNull.Add(ConceptDistance(c, Phi.NullConcept(c.Subsystem)));
        foreach (var c in only2) toNull.Add(ConceptDistance(c, Phi.NullConcept(c.Subsystem)));

        int size = N + M + 1;
        var dm = new double[size, size];
        double inf = max + 1;
        for (int i = 0; i < size; i++)
            for (int j = 0; j < size; j++) dm[i, j] = inf;
        for (int i = 0; i < N; i++)
            for (int j = 0; j < M; j++) dm[i, N + j] = distances[i, j];
        for (int i = 0; i < N; i++)
            for (int j = 0; j < M; j++) dm[N + j, i] = distances[i, j];
        for (int i = 0; i < N + M; i++) { dm[size - 1, i] = toNull[i]; dm[i, size - 1] = toNull[i]; }
        dm[size - 1, size - 1] = 0;

        var d1 = new double[size];
        var d2 = new double[size];
        double s1 = 0, s2 = 0;
        for (int i = 0; i < N; i++) { d1[i] = only1[i].Phi; s1 += d1[i]; }
        for (int j = 0; j < M; j++) { d2[N + j] = only2[j].Phi; s2 += d2[N + j]; }
        d2[size - 1] = s1 - s2;
        return Emd(d1, d2, dm);
    }

    /// <summary>Concept nul du sous-systeme (purview vide).</summary>
    public static Concept NullConcept(Sub sub)
    {
        return new Concept(
            new int[0],
            new Ria(0, Dir.Cause, new int[0], new int[0], null, sub.NullRep, null),
            new Ria(0, Dir.Effect, new int[0], new int[0], null, sub.NullRep, null),
            sub);
    }

    // -----------------------------------------------------------------
    //  SIA : irreducibilite de systeme
    // -----------------------------------------------------------------

    /// <summary>Matrice des connexions coupees (de `from` vers `to`).</summary>
    public static int[,] CutMatrix(int n, int[] from, int[] to)
    {
        var m = new int[n, n];
        foreach (int a in from)
            foreach (int b in to) m[a, b] = 1;
        return m;
    }

    /// <summary>Phi d'un sous-systeme complet (big-phi).</summary>
    public static double PhiOf(Sub sub)
    {
        if (!IsStrong(sub.Cm, sub.Nodes)) return 0.0;
        var unpartitioned = Ces(sub, Sub.Powerset(sub.Nodes).Where(m => m.Length > 0).ToList());
        if (unpartitioned.Count == 0) return 0.0;

        double best = double.PositiveInfinity;
        foreach (var cut in Sub.DirectedBipartitions(sub.Nodes))
        {
            if (cut.Item1.Length == 0 || cut.Item2.Length == 0) continue;
            var cm2 = ApplyCut(sub.Cm, cut.Item1, cut.Item2);
            var cutSub = new Sub(sub.Net, sub.State, cm2, sub.Nodes);
            // Mecanismes : ceux de la CES non partitionnee et ceux coupes par la coupe.
            var mechs = unpartitioned.Select(c => c.Mech).ToList();
            foreach (var cm in CutMechanisms(sub.Nodes, cut.Item1, cut.Item2))
                if (!mechs.Any(m => m.SequenceEqual(cm))) mechs.Add(cm);
            var partitioned = Ces(cutSub, mechs);
            double phi = CesDistance(unpartitioned, partitioned);
            if (phi == 0) return 0.0;
            if (phi < best) best = phi;
        }
        return best;
    }

    private static int[,] ApplyCut(int[,] cm, int[] from, int[] to)
    {
        var cut = CutMatrix(cm.GetLength(0), from, to);
        var res = new int[cm.GetLength(0), cm.GetLength(1)];
        for (int i = 0; i < res.GetLength(0); i++)
            for (int j = 0; j < res.GetLength(1); j++)
                res[i, j] = cut[i, j] == 0 ? cm[i, j] : 0;
        return res;
    }

    /// <summary>Les mecanismes coupes par une coupe (PyPhi all_cut_mechanisms).</summary>
    private static List<int[]> CutMechanisms(int[] indices, int[] from, int[] to)
    {
        var res = new List<int[]>();
        foreach (var m in Sub.Powerset(indices).Where(x => x.Length > 0))
        {
            bool split = false;
            foreach (int a in m)
                foreach (int b in m)
                    if (from.Contains(a) && to.Contains(b)) split = true;
            if (split) res.Add(m);
        }
        return res;
    }
}

/// <summary>Portage de `ict.trajectories` : evolution d'un reseau dans son espace d'etats.
///
/// Convention little-endian (celle de PyPhi) : le bit de poids faible correspond au noeud 0.

/// <summary>Petit traceur SVG (BCL uniquement) : cadres, barres, courbes, textes et legendes.</summary>
public static class SvgPlot
{
    private const string Police = "font-family=\"DejaVu Sans, Verdana, sans-serif\"";
    private const string TailleDefaut = "font-size=\"12\"";

    /// <summary>Un nombre sans culture ni zeros de queue superflus.</summary>
    public static string Num(double x) => x.ToString("0.##", CultureInfo.InvariantCulture);

    /// <summary>Les caracteres reserves du XML dans un texte.</summary>
    public static string Echap(string s) => s.Replace("&", "&amp;").Replace("<", "&lt;").Replace(">", "&gt;");

    /// <summary>Texte ; `extra` porte l'ancrage, la couleur, la rotation, et
    /// eventuellement une taille de police. Un `font-size` fourni dans `extra`
    /// remplace la taille par defaut : le meme attribut ne doit jamais apparaitre
    /// deux fois, sans quoi le SVG cesse d'etre du XML bien forme.</summary>
    public static string Texte(double x, double y, string s, string extra = "")
        => $"<text x=\"{Num(x)}\" y=\"{Num(y)}\" {Police} " +
           (extra.Contains("font-size=") ? "" : TailleDefaut + " ") +
           $"{extra}>{Echap(s)}</text>";

    /// <summary>Segment.</summary>
    public static string Ligne(double x1, double y1, double x2, double y2, string extra = "")
        => $"<line x1=\"{Num(x1)}\" y1=\"{Num(y1)}\" x2=\"{Num(x2)}\" y2=\"{Num(y2)}\" {extra} />";

    /// <summary>Rectangle.</summary>
    public static string Rect(double x, double y, double l, double h, string extra = "")
        => $"<rect x=\"{Num(x)}\" y=\"{Num(y)}\" width=\"{Num(l)}\" height=\"{Num(h)}\" {extra} />";

    /// <summary>Disque (marqueur d'une courbe).</summary>
    public static string Disque(double cx, double cy, double r, string extra = "")
        => $"<circle cx=\"{Num(cx)}\" cy=\"{Num(cy)}\" r=\"{Num(r)}\" {extra} />";

    /// <summary>Ligne brisee.</summary>
    public static string Polyligne(IEnumerable<(double X, double Y)> points, string extra = "")
        => $"<polyline points=\"{string.Join(" ", points.Select(p => Num(p.X) + "," + Num(p.Y)))}\" {extra} />";

    /// <summary>Le document SVG complet, fond blanc.</summary>
    public static string Document(double largeur, double hauteur, string corps)
        => $"<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"{Num(largeur)}\" height=\"{Num(hauteur)}\" " +
           $"viewBox=\"0 0 {Num(largeur)} {Num(hauteur)}\">\n<rect width=\"100%\" height=\"100%\" fill=\"white\" />\n{corps}</svg>";
}

/// <summary>Formatage compatible avec la source Python (repr des etats, listes et flottants).</summary>
public static class Fmt
{
    /// <summary>Repr d'un etat : (0, 0, 0).</summary>
    public static string State(int[] s) => "(" + string.Join(", ", s) + ")";

    /// <summary>Repr d'une liste d'etats : [(0, 0, 0), (0, 0, 0)].</summary>
    public static string States(IEnumerable<int[]> states)
        => "[" + string.Join(", ", states.Select(State)) + "]";

    /// <summary>Repr d'un flottant comme le fait Python (1.0 et non 1).</summary>
    public static string Float(double x)
    {
        var s = x.ToString(CultureInfo.InvariantCulture);
        return s.IndexOfAny(new[] { '.', 'e', 'E' }) < 0 ? s + ".0" : s;
    }

    /// <summary>Repr d'une liste de flottants arrondis : [0.188, 0.188].</summary>
    public static string Floats(IEnumerable<double> values, int digits)
        => "[" + string.Join(", ", values.Select(v => Float(Phi.ArrondiPython(v, digits)))) + "]";

    /// <summary>Repr d'un dictionnaire de bassins : {((0, 0, 0),): 1, ((0, 0, 1), (1, 0, 0), (1, 1, 0)): 7}.</summary>
    public static string Basins(List<(List<int[]> Signature, int Count)> basins)
        => "{" + string.Join(", ", basins.Select(b =>
            "(" + string.Join(", ", b.Signature.Select(State)) + (b.Signature.Count == 1 ? "," : "") + "): " + b.Count)) + "}";

    /// <summary>Repr d'une matrice de connectivite, comme celui d'un tableau numpy.
    ///
    /// La cm par defaut de PyPhi est `np.ones` (flottante : "1.") ; celle de
    /// l'exemple XOR est un tableau d'entiers ("1"). `flottant` reproduit cette
    /// difference d'affichage.</summary>
    public static string Matrice(int[,] cm, bool flottant = false)
    {
        var res = new List<string>();
        for (int i = 0; i < cm.GetLength(0); i++)
        {
            var cells = new List<string>();
            for (int j = 0; j < cm.GetLength(1); j++)
                cells.Add(flottant ? cm[i, j].ToString("F1", CultureInfo.InvariantCulture).TrimEnd('0')
                                   : cm[i, j].ToString(CultureInfo.InvariantCulture));
            res.Add((i == 0 ? "[[" : " [") + string.Join(" ", cells) + "]"
                    + (i == cm.GetLength(0) - 1 ? "]" : ""));
        }
        return string.Join("\n", res);
    }

    /// <summary>Repr des etiquettes de noeuds, comme celui de PyPhi :
    /// NodeLabels(('A', 'B', 'C')). Le nom de classe est celui de PyPhi : il
    /// identifie le type de l'objet, la valeur restant la suite d'etiquettes.</summary>
    public static string Labels(IEnumerable<string> labels)
        => "NodeLabels((" + string.Join(", ", labels.Select(l => "'" + l + "'")) + "))";

    /// <summary>Point fixe a d decimales, avec l'arrondi de Python (round, au pair).</summary>
    public static string Fixe(double x, int d)
        => Phi.ArrondiPython(x, d).ToString("F" + d, CultureInfo.InvariantCulture);

    /// <summary>Flottant avec signe explicite, comme le format `+11.4f` de Python :
    /// +0.4833, -1.3750. Le signe fait partie de la chaine, comme en Python ;
    /// l'alignement a droite se fait ensuite sur la chaine complete.</summary>
    public static string Signe(double x, int d)
    {
        string s = x.ToString("F" + d, CultureInfo.InvariantCulture);
        return s.StartsWith("-") ? s : "+" + s;
    }

    /// <summary>Notation exponentielle comme Python : 0.00e+00.
    ///
    /// .NET ecrit l'exposant sur trois chiffres (0.00e+000) ; Python sur deux.
    /// Les deux caracteres de l'exposant imprimes par la source sont restitues.</summary>
    public static string Expo(double x)
    {
        string s = x.ToString("e2", CultureInfo.InvariantCulture).ToLowerInvariant();
        return System.Text.RegularExpressions.Regex.Replace(s, @"e([+-])0(\d\d)$", "e$1$2");
    }

    /// <summary>Un etat en chaine de bits : (1, 0, 0) -&gt; "100".</summary>
    public static string Bits(int[] s) => string.Concat(s.Select(b => b.ToString(CultureInfo.InvariantCulture)));

    /// <summary>Une liste d'etats en chaines de bits : [(0, 0, 0), (1, 0, 0)] -&gt; "000 100".</summary>
    public static string BitsListe(IEnumerable<int[]> states) => string.Join(" ", states.Select(Bits));
}

/// <summary>Tolerances nommees et assertions executables du jumeau.
///
/// Une valeur flottante imprimee s'asserte a UNE UNITE de son dernier chiffre imprime
/// (jamais plus serre) ; les entiers (comptes, tailles, indices) s'assertent exactement.
/// Les tolerances sont declarees ici, avant les calculs qui les utilisent.</summary>
public static class Verif
{
    /// <summary>Paysage et resume : valeurs affichees a 4 decimales.</summary>
    public const double TolPhi4D = 1e-4;

    /// <summary>Phi le long d'une trajectoire : valeurs affichees a 3 decimales.</summary>
    public const double TolPhi3D = 1e-3;

    /// <summary>Legendes des figures : moyenne affichee a 2 decimales.</summary>
    public const double TolPhi2D = 1e-2;

    /// <summary>Portes de degenerescence : valeurs affichees a 6 decimales.</summary>
    public const double TolPhi6D = 1e-6;

    /// <summary>Critere de la porte G3, repris de la source : |Phi - 1.875| &lt;= 1e-3.</summary>
    public const double TolPlateauXor = 1e-3;

    /// <summary>Criteres de porte repris de la source (G1/G2/G3).</summary>
    public const double TolPhiGate = 1e-9;

    /// <summary>Epsilon de representation : jamais un resserrement de la tolerance.</summary>
    public const double TolBruitArrondi = 1e-12;

    /// <summary>Leve une exception des que la condition n'est pas verifiee.</summary>
    public static void Exiger(string label, bool condition, string detail)
    {
        if (!condition) throw new Exception($"ASSERTION : {label} — {detail}");
    }

    /// <summary>Assertion sur une valeur flottante, a une tolerance donnee (une unite
    /// du dernier chiffre imprime, jamais plus serre).</summary>
    public static void ExigerEgal(string label, double obtenu, double attendu, double tol)
    {
        Exiger(label, Math.Abs(obtenu - attendu) <= tol,
               $"attendu {Fmt.Float(attendu)}, obtenu {Fmt.Float(obtenu)}, tolerance {tol:G3}");
    }

    /// <summary>Assertion sur un entier (compte, taille, indice) : egalite exacte.</summary>
    public static void ExigerExact(string label, int obtenu, int attendu)
    {
        Exiger(label, obtenu == attendu, $"attendu {attendu}, obtenu {obtenu}");
    }

    /// <summary>Assertion sur une egalite exacte (booleen, etiquette, verbe de verdict).</summary>
    public static void ExigerTexte(string label, string obtenu, string attendu)
    {
        Exiger(label, obtenu == attendu, $"attendu {attendu}, obtenu {obtenu}");
    }

    /// <summary>Valeur au niveau du bruit d'arrondi : assertee par sa borne.</summary>
    public static void ExigerBorne(string label, double obtenu, double borne)
    {
        Exiger(label, Math.Abs(obtenu) <= borne, $"attendu |{obtenu}| &lt;= {borne:G3}, obtenu {Fmt.Float(obtenu)}");
    }

    /// <summary>Assertion sur un chemin d'etats : reference donnee en bits ("000 100 001").</summary>
    public static void ExigerChemin(string label, IReadOnlyList<int[]> chemin, string reference)
    {
        string obtenu = Fmt.BitsListe(chemin);
        Exiger(label, obtenu == reference, $"attendu [{reference}], obtenu [{obtenu}]");
    }

    /// <summary>Assertion sur une suite de valeurs de Phi (une par etape du chemin).</summary>
    public static void ExigerPhis(string label, IReadOnlyList<double> phis, double[] attendus, double tol)
    {
        Exiger(label + " (longueur)", phis.Count == attendus.Length,
               $"attendu {attendus.Length} valeurs, obtenu {phis.Count}");
        for (int i = 0; i < Math.Min(phis.Count, attendus.Length); i++)
            ExigerEgal($"{label} pas {i}", phis[i], attendus[i], tol);
    }

    /// <summary>Une unite du dernier chiffre imprime, en decimal : 10^-decimales.</summary>
    public static decimal UniteAffichee(int decimales)
    {
        decimal unite = 1m;
        for (int i = 0; i < decimales; i++) unite /= 10m;
        return unite;
    }

    /// <summary>Assertion sur une valeur imprimee par la source, donnee par son literal
    /// decimal (tel qu'imprime) : ecart d'au plus UNE UNITE de son dernier chiffre
    /// imprime. L'ecart se mesure en decimal, comme les valeurs imprimees : en double,
    /// |1.875 - 1.874999| vaut 1.0000000000287557e-06, un peu plus qu'une unite
    /// imprimee, alors que l'ecart imprime vaut exactement une unite.</summary>
    public static void ExigerAffiche(string label, double obtenu, decimal attendu, int decimales)
    {
        decimal ecart = Math.Abs(Convert.ToDecimal(obtenu) - attendu);
        Exiger(label, ecart <= UniteAffichee(decimales),
               $"attendu {attendu} a une unite du dernier chiffre imprime pres ({decimales} decimales), " +
               $"obtenu {Fmt.Float(obtenu)}, ecart {ecart}");
    }

    /// <summary>Assertion sur un dictionnaire de bassins : signatures (en bits) et tailles, exactes.</summary>
    public static void ExigerBassins(string nom, List<(List<int[]> Signature, int Count)> bassins,
                                     string[] signatures, int[] tailles)
    {
        Exiger(nom + " (nombre d'attracteurs)", bassins.Count == signatures.Length,
               $"attendu {signatures.Length} attracteurs, obtenu {bassins.Count}");
        for (int i = 0; i < Math.Min(bassins.Count, signatures.Length); i++)
        {
            Exiger($"{nom} bassin {i} (signature)", Fmt.BitsListe(bassins[i].Signature) == signatures[i],
                   $"attendu [{signatures[i]}], obtenu [{Fmt.BitsListe(bassins[i].Signature)}]");
            ExigerExact($"{nom} bassin {i} (taille)", bassins[i].Count, tailles[i]);
        }
    }
}

// ===========================================================================
//  Couche macro : coarse-graining (PyPhi 1.2.0, module `pyphi.macro`)
// ===========================================================================

/// <summary>Un coarse-grain : partition des indices micro en macro-elements, et
/// regroupement des etats micro par nombre de bits actifs.
///
/// Comme chez PyPhi, le regroupement d'un groupe de k elements est une
/// partition de l'ensemble des sommes possibles du groupe ({0..k}) : le bit
/// macro vaut 0 si la somme des bits du groupe appartient a la premiere classe,
/// 1 sinon. Les groupes sont donnes en indices micro globaux ; `Reindex` les
/// ramene aux positions du systeme, comme `CoarseGrain.reindex` de PyPhi.</summary>
public sealed class CoarseGrain
{
    /// <summary>Les groupes : indices micro (croissants) de chaque macro-element.</summary>
    public readonly int[][] Partition;

    /// <summary>Pour chaque groupe, la premiere classe des sommes (bit macro = 0).</summary>
    public readonly int[][] ClassZero;

    public CoarseGrain(int[][] partition, int[][] classZero)
    {
        Partition = partition;
        ClassZero = classZero;
    }

    /// <summary>Les indices micro couverts, croissants.</summary>
    public int[] MicroIndices =>
        Partition.SelectMany(g => g).Distinct().OrderBy(i => i).ToArray();

    /// <summary>Les groupes reindexes sur les positions du systeme.</summary>
    public int[][] Reindex()
    {
        var micro = MicroIndices;
        var pos = new Dictionary<int, int>();
        for (int i = 0; i < micro.Length; i++) pos[micro[i]] = i;
        return Partition.Select(g => g.Select(i => pos[i]).ToArray()).ToArray();
    }

    /// <summary>L'etat macro correspondant a un etat micro (indexe par position).</summary>
    public int[] MacroState(int[] microState)
    {
        var res = new int[Partition.Length];
        for (int g = 0; g < Partition.Length; g++)
        {
            int somme = 0;
            foreach (int p in Partition[g]) somme += microState[p];
            res[g] = ClassZero[g].Contains(somme) ? 0 : 1;
        }
        return res;
    }

    /// <summary>Repr du coarse-grain, comme le tuple de PyPhi.
    ///
    /// Un groupe d'un seul element porte la virgule finale du tuple Python :
    /// `((0,),)` et non `((0))`.</summary>
    public string ToStringPython()
    {
        string Groupe(int[] g) => g.Length == 1
            ? "(" + g[0] + ",)"
            : "(" + string.Join(", ", g) + ")";
        // Le tuple exterieur porte lui aussi sa virgule quand il n'a qu'un
        // groupe : `((0, 1),)` et non `((0, 1))`.
        string corps = string.Join(", ", Partition.Select(Groupe));
        return Partition.Length == 1 ? "(" + corps + ",)" : "(" + corps + ")";
    }
}

/// <summary>Le macro-systeme maximal d'une emergence (PyPhi `MacroNetwork`).</summary>
public sealed class MacroNetwork
{
    public readonly CoarseGrain CoarseGrain;
    public readonly double Phi;
    public readonly double MicroPhi;

    public MacroNetwork(CoarseGrain cg, double phi, double microPhi)
    {
        CoarseGrain = cg; Phi = phi; MicroPhi = microPhi;
    }

    /// <summary>L'emergence : la difference des deux phi, arrondie comme PyPhi.</summary>
    public double Emergence => PyPhiMacro.Arrondi(Phi - MicroPhi);
}

/// <summary>Coarse-graining : portage du module `pyphi.macro` de PyPhi 1.2.0.</summary>
public static class PyPhiMacro
{
    /// <summary>Epsilon de PyPhi (constants.EPSILON = 10^-PRECISION).</summary>
    public const double Epsilon = 1e-6;

    /// <summary>La precision d'affichage de PyPhi (6 decimales).</summary>
    public const int Precision = Phi.Precision;

    /// <summary>L'arrondi de PyPhi, delegue au moteur `Phi`.
    ///
    /// Le passage par ce wrapper evite la qualification `global::Phi`, qui ne
    /// resout pas dans le noyau .NET Interactive (le fichier charge par
    /// `#load` y est compile hors de l'espace de noms global).</summary>
    public static double Arrondi(double x) => Phi.ArrondiPython(x, Precision);

    /// <summary>Listes de partitions precalculees de PyPhi (`pyphi/data/partition_lists`) :
    /// l'index n donne les partitions de {0..n-1}, dans l'ordre exact du paquet.
    /// Elles sont embarquees telles quelles : l'ordre d'enumeration decide des
    /// ex aequo (PyPhi garde le premier maximum).</summary>
    private static readonly int[][][][] Partitions =
    {
        new int[][][] { },
        new int[][][] { new int[][] { new int[] { 0 } } },
        new int[][][] {
            new int[][] { new int[] { 0 }, new int[] { 1 } }
        },
        new int[][][] {
            new int[][] { new int[] { 0, 1 }, new int[] { 2 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2 } }
        },
        new int[][][] {
            new int[][] { new int[] { 0, 1, 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 1, 3 }, new int[] { 2 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2, 3 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 2, 3 }, new int[] { 1 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1, 3 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1, 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2, 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1 }, new int[] { 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 3 }, new int[] { 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2, 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2 }, new int[] { 3 } }
        },
        new int[][][] {
            new int[][] { new int[] { 0, 1, 2, 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 1, 2, 4 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 1, 2 }, new int[] { 3, 4 } },
            new int[][] { new int[] { 0, 1, 2 }, new int[] { 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 1, 3, 4 }, new int[] { 2 } },
            new int[][] { new int[] { 0, 1, 3 }, new int[] { 2, 4 } },
            new int[][] { new int[] { 0, 1, 3 }, new int[] { 2 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 1, 4 }, new int[] { 2, 3 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2, 3, 4 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2, 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 1, 4 }, new int[] { 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2, 4 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2 }, new int[] { 3, 4 } },
            new int[][] { new int[] { 0, 1 }, new int[] { 2 }, new int[] { 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 2, 3, 4 }, new int[] { 1 } },
            new int[][] { new int[] { 0, 2, 3 }, new int[] { 1, 4 } },
            new int[][] { new int[] { 0, 2, 3 }, new int[] { 1 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 2, 4 }, new int[] { 1, 3 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1, 3, 4 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1, 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 2, 4 }, new int[] { 1 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1, 4 }, new int[] { 3 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1 }, new int[] { 3, 4 } },
            new int[][] { new int[] { 0, 2 }, new int[] { 1 }, new int[] { 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 3, 4 }, new int[] { 1, 2 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1, 2, 4 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1, 2 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 4 }, new int[] { 1, 2, 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2, 3, 4 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2, 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 4 }, new int[] { 1, 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2, 4 }, new int[] { 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2 }, new int[] { 3, 4 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 2 }, new int[] { 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 3, 4 }, new int[] { 1 }, new int[] { 2 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1, 4 }, new int[] { 2 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1 }, new int[] { 2, 4 } },
            new int[][] { new int[] { 0, 3 }, new int[] { 1 }, new int[] { 2 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 4 }, new int[] { 1, 3 }, new int[] { 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 3, 4 }, new int[] { 2 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 3 }, new int[] { 2, 4 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 3 }, new int[] { 2 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 4 }, new int[] { 1 }, new int[] { 2, 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 4 }, new int[] { 2, 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2, 3, 4 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2, 3 }, new int[] { 4 } },
            new int[][] { new int[] { 0, 4 }, new int[] { 1 }, new int[] { 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1, 4 }, new int[] { 2 }, new int[] { 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2, 4 }, new int[] { 3 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2 }, new int[] { 3, 4 } },
            new int[][] { new int[] { 0 }, new int[] { 1 }, new int[] { 2 }, new int[] { 3 }, new int[] { 4 } }
        }
    };

    // -----------------------------------------------------------------
    //  Enumeration des coarse-grains
    // -----------------------------------------------------------------

    /// <summary>Les partitions possibles de ces indices (ordre de PyPhi).</summary>
    public static List<int[][]> AllPartitions(int[] indices)
    {
        int n = indices.Length;
        var res = new List<int[][]>();
        if (n == 0) return res;
        var liste = Partitions[n];
        for (int i = 0; i < liste.Length; i++)
        {
            // PyPhi remplace la derniere partition par le groupe unique.
            var part = (i == liste.Length - 1)
                ? new[] { Enumerable.Range(0, n).ToArray() }
                : liste[i];
            res.Add(part.Select(blk => blk.Select(k => indices[k]).ToArray()).ToArray());
        }
        return res;
    }

    /// <summary>Les regroupements possibles d'une partition (ordre de PyPhi).</summary>
    public static List<int[][]> AllGroupings(int[][] partition)
    {
        // Un groupe de k elements : les partitions de {0..k} (ses sommes possibles).
        // PyPhi ecarte les groupes dont le regroupement a trois classes ou plus.
        var parGroupe = new List<int[][][]>();
        foreach (var groupe in partition)
        {
            parGroupe.Add(groupe.Length > 1
                ? Partitions[groupe.Length + 1]
                : new[] { new int[][] { new int[] { 0 }, new int[] { 1 } } });
        }

        var res = new List<int[][]>();
        var idx = new int[parGroupe.Count];
        while (true)
        {
            bool ok = true;
            for (int g = 0; g < parGroupe.Count && ok; g++)
                ok = parGroupe[g][idx[g]].Length < 3;
            if (ok)
            {
                var classes = new int[parGroupe.Count][];
                for (int g = 0; g < parGroupe.Count; g++) classes[g] = parGroupe[g][idx[g]][0];
                res.Add(classes);
            }
            // Produit cartesien : le dernier groupe varie le plus vite.
            int curseur = parGroupe.Count - 1;
            while (curseur >= 0)
            {
                idx[curseur]++;
                if (idx[curseur] < parGroupe[curseur].Length) break;
                idx[curseur] = 0;
                curseur--;
            }
            if (curseur < 0) break;
        }
        return res;
    }

    /// <summary>Tous les coarse-grains possibles de ces indices (ordre de PyPhi).</summary>
    public static List<CoarseGrain> AllCoarseGrains(int[] indices)
    {
        var res = new List<CoarseGrain>();
        foreach (var part in AllPartitions(indices))
            foreach (var grp in AllGroupings(part))
                res.Add(new CoarseGrain(part, grp));
        return res;
    }

    // -----------------------------------------------------------------
    //  TPM : conversions et agregation
    // -----------------------------------------------------------------

    /// <summary>TPM state-by-node -> state-by-state (convention de PyPhi).</summary>
    public static double[][] StateByNode2StateByState(double[][] tpm)
    {
        int n = tpm[0].Length;
        int s = 1 << n;
        var res = new double[s][];
        for (int i = 0; i < s; i++) res[i] = new double[s];
        bool deterministe = true;
        foreach (var ligne in tpm)
            foreach (var v in ligne)
                if (v > 0 && v < 1) { deterministe = false; break; }
        for (int p = 0; p < s; p++)
        {
            if (deterministe)
            {
                int c = 0;
                for (int i = 0; i < n; i++) if (tpm[p][i] >= 0.5) c |= 1 << i;
                res[p][c] = 1.0;
            }
            else
            {
                for (int c = 0; c < s; c++)
                {
                    double pr = 1.0;
                    for (int i = 0; i < n; i++)
                        pr *= ((c >> i) & 1) == 1 ? tpm[p][i] : 1.0 - tpm[p][i];
                    res[p][c] = pr;
                }
            }
        }
        return res;
    }

    /// <summary>TPM state-by-state -> state-by-node (convention de PyPhi).</summary>
    public static double[][] StateByState2StateByNode(double[][] sbs)
    {
        int s = sbs.Length;
        int n = 0;
        while ((1 << n) < s) n++;
        var res = new double[s][];
        for (int i = 0; i < s; i++) res[i] = new double[n];
        for (int p = 0; p < s; p++)
            for (int c = 0; c < s; c++)
                for (int i = 0; i < n; i++)
                    if (((c >> i) & 1) == 1) res[p][i] += sbs[p][c];
        return res;
    }

    /// <summary>La TPM state-by-state est-elle conditionnellement independante ?
    /// PyPhi ecarte les coarse-grains dont elle ne l'est pas : le test est
    /// l'aller-retour state-by-state -> state-by-node -> state-by-state, qui
    /// ne se referme que si la TPM se factorise par noeud.</summary>
    public static bool ConditionallyIndependent(double[][] sbs)
    {
        var retour = StateByNode2StateByState(StateByState2StateByNode(sbs));
        for (int i = 0; i < sbs.Length; i++)
            for (int j = 0; j < sbs[i].Length; j++)
            {
                double ecart = Math.Abs(sbs[i][j] - retour[i][j]);
                if (ecart > 1e-8 + 1e-5 * Math.Abs(sbs[i][j])) return false;
            }
        return true;
    }

    /// <summary>TPM state-by-state du macro-systeme : repli des micro-etats sur les
    /// macro-etats, puis renormalisation des lignes.</summary>
    public static double[][] MacroTpmSbs(CoarseGrain cg, double[][] microSbs)
    {
        int nMicro = cg.MicroIndices.Length;
        int nMacro = cg.Partition.Length;
        int s = microSbs.Length;
        var map = new int[s];
        for (int p = 0; p < s; p++)
        {
            var etat = new int[nMicro];
            for (int i = 0; i < nMicro; i++) etat[i] = (p >> i) & 1;
            var macro = cg.MacroState(etat);
            int idx = 0;
            for (int g = 0; g < nMacro; g++) if (macro[g] == 1) idx |= 1 << g;
            map[p] = idx;
        }
        int ms = 1 << nMacro;
        var res = new double[ms][];
        for (int i = 0; i < ms; i++) res[i] = new double[ms];
        for (int p = 0; p < s; p++)
            for (int c = 0; c < s; c++)
                res[map[p]][map[c]] += microSbs[p][c];
        for (int i = 0; i < ms; i++)
        {
            double somme = res[i].Sum();
            if (somme > 0) for (int j = 0; j < ms; j++) res[i][j] /= somme;
        }
        return res;
    }

    // -----------------------------------------------------------------
    //  Phi macro
    // -----------------------------------------------------------------

    /// <summary>La TPM state-by-node d'un sous-systeme, indexee par position.</summary>
    private static double[][] SubTpm(Net net, int[] etat, int[,] cm, int[] nodes)
    {
        var sub = new Sub(net, etat, cm, nodes);
        int k = nodes.Length;
        var tpm = new double[1 << k][];
        for (int i = 0; i < (1 << k); i++) tpm[i] = new double[k];
        for (int m = 0; m < k; m++)
        {
            int noeud = nodes[m];
            var parents = sub.Inputs[noeud];
            for (int s = 0; s < (1 << k); s++)
            {
                int p = 0;
                for (int j = 0; j < parents.Length; j++)
                {
                    int pos = Array.IndexOf(nodes, parents[j]);
                    if (((s >> pos) & 1) == 1) p |= 1 << j;
                }
                tpm[s][m] = sub.NodeOn[noeud][p];
            }
        }
        return tpm;
    }

    /// <summary>Les connexions coupees : de `from` vers `to` (convention de PyPhi).</summary>
    private static int[,] Couper(int[,] cm, int[] from, int[] to)
    {
        int n = cm.GetLength(0);
        var res = new int[n, n];
        for (int i = 0; i < n; i++)
            for (int j = 0; j < n; j++)
                res[i, j] = cm[i, j];
        foreach (int a in from)
            foreach (int b in to)
                res[a, b] = 0;
        return res;
    }

    /// <summary>Les mecanismes macro coupes par une coupe micro.
    ///
    /// Regle de PyPhi (`MacroSubsystem.cut_mechanisms`) : un mecanisme macro
    /// est coupe lorsque son EXPANSION MICRO contient a la fois un noeud de
    /// `from` et un noeud de `to` (les deux noeuds peuvent appartenir a des
    /// groupes macro differents). L'implementation de reference decide par
    /// `Cut.splits_mechanism`, c'est-a-dire par la presence d'une connexion
    /// coupee entre deux elements du mecanisme.</summary>
    private static List<int[]> CutMechanisms(CoarseGrain cg, int[] from, int[] to)
    {
        var res = new List<int[]>();
        int nMacro = cg.Partition.Length;
        foreach (var m in Sub.Powerset(Enumerable.Range(0, nMacro).ToArray()))
        {
            if (m.Length == 0) continue;
            bool depuis = false, vers = false;
            foreach (int g in m)
                foreach (int i in cg.Partition[g])
                {
                    if (from.Contains(i)) depuis = true;
                    if (to.Contains(i)) vers = true;
                }
            if (depuis && vers) res.Add(m);
        }
        return res;
    }

    /// <summary>Le phi d'un coarse-grain applique a un sous-systeme micro.
    ///
    /// `mesure` vaut false quand la TPM macro n'est pas conditionnellement
    /// independante : PyPhi ecarte alors ce coarse-grain (ConditionallyDependentError).
    /// Le calcul reprend celui de PyPhi : SIA sur le macro-systeme, les coupes
    /// portant sur les indices MICRO (coupure appliquee au micro, puis
    /// re-agregation).</summary>
    public static double PhiMacro(Net microNet, int[] microState, int[] system,
                                   CoarseGrain cg, out bool mesure)
    {
        mesure = false;
        int nMacro = cg.Partition.Length;
        var cgPos = new CoarseGrain(cg.Reindex(), cg.ClassZero);

        // Etat du sous-systeme, indexe par position.
        var etat = new int[system.Length];
        for (int i = 0; i < system.Length; i++) etat[i] = microState[system[i]];

        // --- TPM macro non coupee --------------------------------------
        var microSbs = StateByNode2StateByState(SubTpm(microNet, microState, microNet.Cm, system));
        var macroSbs = MacroTpmSbs(cgPos, microSbs);
        var macroSbn = StateByState2StateByNode(macroSbs);
        if (!ConditionallyIndependent(macroSbs)) return double.NaN;

        var macroState = cgPos.MacroState(etat);
        var macroNodes = Enumerable.Range(0, nMacro).ToArray();
        var macroNet = new Net(macroSbn, Net.AllOnes(nMacro));
        var macroSub = new Sub(macroNet, macroState, macroNet.Cm, macroNodes);

        var unpartitioned = Phi.Ces(macroSub,
            Sub.Powerset(macroNodes).Where(m => m.Length > 0).ToList());
        if (unpartitioned.Count == 0) { mesure = true; return 0.0; }

        // --- SIA : les coupes portent sur les indices micro ------------
        double best = double.PositiveInfinity;
        foreach (var cut in Sub.DirectedBipartitions(system))
        {
            if (cut.Item1.Length == 0 || cut.Item2.Length == 0) continue;

            // TPM micro coupee, puis re-agregation macro.
            var cutCm = Couper(microNet.Cm, cut.Item1, cut.Item2);
            var cutSbs = StateByNode2StateByState(SubTpm(microNet, microState, cutCm, system));
            var cutMacroSbs = MacroTpmSbs(cgPos, cutSbs);
            var cutMacroSbn = StateByState2StateByNode(cutMacroSbs);
            var cutMacroNet = new Net(cutMacroSbn, Net.AllOnes(nMacro));
            var cutMacroSub = new Sub(cutMacroNet, macroState, cutMacroNet.Cm, macroNodes);

            var mechs = unpartitioned.Select(c => c.Mech).ToList();
            foreach (var cm in CutMechanisms(cgPos, cut.Item1, cut.Item2))
                if (!mechs.Any(m => m.SequenceEqual(cm))) mechs.Add(cm);
            var partitioned = Phi.Ces(cutMacroSub, mechs);

            double phi = Phi.CesDistance(unpartitioned, partitioned);
            if (phi == 0) { mesure = true; return 0.0; }
            if (phi < best) best = phi;
        }
        mesure = true;
        return best;
    }

    /// <summary>L'emergence : le coarse-grain de phi maximal, sur tous les
    /// sous-systemes et tous les coarse-grains (comme `pyphi.macro.emergence`).</summary>
    public static MacroNetwork Emergence(Net microNet, int[] microState)
    {
        double microPhi = Phi.PhiOf(new Sub(microNet, microState, microNet.Cm,
            Enumerable.Range(0, microNet.N).ToArray()));
        double maxPhi = double.NegativeInfinity;
        CoarseGrain? meilleur = null;
        foreach (var system in Sub.Powerset(Enumerable.Range(0, microNet.N).ToArray()))
        {
            foreach (var cg in AllCoarseGrains(system))
            {
                double phi = PhiMacro(microNet, microState, system, cg, out bool mesure);
                if (!mesure) continue;
                if (phi - maxPhi > Epsilon)
                {
                    maxPhi = phi;
                    meilleur = cg;
                }
            }
        }
        return new MacroNetwork(meilleur ?? new CoarseGrain(new int[0][], new int[0][]),
                                maxPhi, microPhi);
    }

    /// <summary>Les phi de tous les coarse-grains d'un systeme (`phi_by_grain`).</summary>
    public static List<(int NMacro, double Phi, int[] System, CoarseGrain? Grain)>
        PhiByGrain(Net microNet, int[] microState)
    {
        var res = new List<(int, double, int[], CoarseGrain?)>();
        foreach (var system in Sub.Powerset(Enumerable.Range(0, microNet.N).ToArray()))
        {
            if (system.Length == 0) continue;
            double microPhi = Phi.PhiOf(new Sub(microNet, microState, microNet.Cm, system));
            res.Add((system.Length, microPhi, system, null));
            foreach (var cg in AllCoarseGrains(system))
            {
                double phi = PhiMacro(microNet, microState, system, cg, out bool mesure);
                if (!mesure) continue;
                res.Add((cg.Partition.Length, phi, system, cg));
            }
        }
        return res;
    }

    /// <summary>L'information effective (Hoel) : H(moyenne) - H(moyenne | etat).</summary>
    public static double EffectiveInfo(Net net)
    {
        var sbs = StateByNode2StateByState(net.Tpm);
        int s = sbs.Length;
        var moyenne = new double[s];
        for (int p = 0; p < s; p++)
            for (int c = 0; c < s; c++)
                moyenne[c] += sbs[p][c] / s;
        double hMoyen = Entropie(moyenne);
        double hConditionnel = 0;
        for (int p = 0; p < s; p++) hConditionnel += Entropie(sbs[p]);
        return hMoyen - hConditionnel / s;
    }

    /// <summary>Entropie de Shannon (base 2).</summary>
    public static double Entropie(double[] p)
    {
        double h = 0;
        foreach (var v in p)
            if (v > 0) h -= v * Math.Log(v, 2);
        return h;
    }
}
