// SPDX-License-Identifier: GPL-3.0-or-later
// Portage de PyPhi 1.2.0 (c) 2014-2019 William GP Mayner : oeuvre derivee,
// elle garde la licence de PyPhi (GPL version 3 ou ulterieure).
#nullable enable
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

//  PyPhiActual.cs — le module `pyphi.actual` de PyPhi 1.2.0, porte en BCL.
//
//  Provenance : equivalent de `pyphi/actual.py` (PyPhi 1.2.0), lui-meme porte
//  par Albantakis L., Marshall W., Hoel E., Tononi G. (2019), "What Caused
//  What? A quantitative Account of Actual Causation Using Dynamical Causal
//  Networks", Entropy 21(5), 459.
//
//  Portage SANS modification de l'algorithme : la recurrence de la force alpha
//  (partition MIP, probabilite non partitionnee, rapport en base 2 arrondi)
//  suit celle de la reference ; les repertoires, les partitions et la
//  connectivite sont ceux de l'organe deja present `PyPhiBcl.cs`, charge par
//  `#load` (aucune reimplementation de Phi / MIP / CES).
//
//  Aucune dependance exterieur : BCL .NET uniquement.
//
//  Convention d'etats : comme `PyPhiBcl.cs`, l'etat d'un noeud i est le bit i
//  de l'index d'etat (little-endian) ; `Tpm[etat][noeud]` est la probabilite
//  que le noeud soit ON dans l'etat suivant.

/// <summary>Analyse d'irreducibilite d'un repertoire (PyPhi : AcRepertoireIrreducibilityAnalysis).</summary>
public sealed class AcRia
{
    /// <summary>Force alpha : log2(probabilite / probabilite partitionnee).</summary>
    public readonly double Alpha;

    /// <summary>Direction temporelle (cause : avant la transition ; effet : apres).</summary>
    public readonly Dir Direction;

    /// <summary>Le mecanisme analysé.</summary>
    public readonly int[] Mech;

    /// <summary>Le purview sur lequel le mecanisme est evalue.</summary>
    public readonly int[] Pur;

    /// <summary>La partition MIP qui minimise l'ecart (null si aucune).</summary>
    public readonly Part[]? Partition;

    /// <summary>Probabilite non partitionnee de l'etat du purview.</summary>
    public readonly double Probability;

    /// <summary>Probabilite partitionnee de l'etat du purview.</summary>
    public readonly double PartitionedProbability;

    /// <summary>Etiquettes des noeuds (pour l'affichage).</summary>
    public readonly string[] Labels;

    public AcRia(double alpha, Dir direction, int[] mech, int[] pur,
                 Part[]? partition, double probability, double partitionedProbability,
                 string[] labels)
    {
        Alpha = alpha;
        Direction = direction;
        Mech = mech;
        Pur = pur;
        Partition = partition;
        Probability = probability;
        PartitionedProbability = partitionedProbability;
        Labels = labels;
    }

    /// <summary>Vrai si alpha &gt; 0 (PyPhi : `bool(ria)`).</summary>
    public bool Truthy => Alpha > 0 && !Actual.Eq(Alpha, 0);
}

/// <summary>Un lien causal : un mecanisme, un purview et la force alpha qui les relie.</summary>
public sealed class CausalLink
{
    public readonly AcRia Ria;

    public CausalLink(AcRia ria) { Ria = ria; }

    public double Alpha => Ria.Alpha;
    public Dir Direction => Ria.Direction;
    public int[] Mechanism => Ria.Mech;
    public int[] Purview => Ria.Pur;
    public bool Truthy => Ria.Truthy;

    public override string ToString() => Actual.FmtLink(this);
}

/// <summary>Une transition d'etat : l'etat d'avant et l'etat d'apres d'un reseau.</summary>
public sealed class Transition
{
    public readonly Net Net;

    /// <summary>Etat du reseau a t-1.</summary>
    public readonly int[] BeforeState;

    /// <summary>Etat du reseau a t.</summary>
    public readonly int[] AfterState;

    /// <summary>Indices des noeuds du cote CAUSE.</summary>
    public readonly int[] CauseIndices;

    /// <summary>Indices des noeuds du cote EFFET.</summary>
    public readonly int[] EffectIndices;

    /// <summary>Noeuds couverts par la transition (union des deux cotes).</summary>
    public readonly int[] NodeIndices;

    /// <summary>Systeme des causes : etat POSTERIEUR, conditions de fond figees a l'etat anterieur.</summary>
    public readonly Sub CauseSystem;

    /// <summary>Systeme des effets : etat ANTERIEUR, conditions de fond figees a l'etat anterieur.</summary>
    public readonly Sub EffectSystem;

    public Transition(Net net, int[] beforeState, int[] afterState,
                      int[] causeIndices, int[] effectIndices)
    {
        Net = net;
        BeforeState = beforeState;
        AfterState = afterState;
        CauseIndices = causeIndices;
        EffectIndices = effectIndices;
        NodeIndices = causeIndices.Concat(effectIndices).Distinct().OrderBy(i => i).ToArray();
        // PyPhi conditionne les DEUX systemes sur l'etat anterieur (les
        // conditions de fond sont figees), puis bascule le systeme de cause
        // sur l'etat posterieur.
        CauseSystem = new Sub(net, afterState, net.Cm, NodeIndices, beforeState);
        EffectSystem = new Sub(net, beforeState, net.Cm, NodeIndices, beforeState);
        Actual.CheckStateReachable(CauseSystem);
    }

    /// <summary>Indices des noeuds du mecanisme, pour une direction.</summary>
    public int[] MechanismIndices(Dir dir) => dir == Dir.Cause ? EffectIndices : CauseIndices;

    /// <summary>Indices des noeuds du purview, pour une direction.</summary>
    public int[] PurviewIndices(Dir dir) => dir == Dir.Cause ? CauseIndices : EffectIndices;

    /// <summary>Etat lu pour une direction : avant (cause) ou apres (effet).</summary>
    public int[] StateOf(Dir dir) => dir == Dir.Cause ? BeforeState : AfterState;
}

/// <summary>Le module `pyphi.actual` : causalite evenementielle et force alpha.</summary>
public static class Actual
{
    /// <summary>Precision de PyPhi (config.PRECISION).</summary>
    public const int Precision = 6;

    /// <summary>Tolerance de PyPhi (constants.EPSILON = 10^-PRECISION).</summary>
    public const double Epsilon = 1e-6;

    // -----------------------------------------------------------------
    //  Outils numeriques
    // -----------------------------------------------------------------

    /// <summary>Comparaison a la precision de PyPhi (utils.eq).</summary>
    public static bool Eq(double x, double y) => Math.Abs(x - y) <= Epsilon;

    /// <summary>log2 arrondi a la precision de PyPhi (arrondi au plus proche pair).</summary>
    public static double Log2(double x) => Math.Round(Math.Log(x, 2.0), Precision);

    // -----------------------------------------------------------------
    //  Probabilites
    // -----------------------------------------------------------------

    /// <summary>Repertoire du systeme dans la direction demandee.</summary>
    public static Rep Repertoire(Transition tr, Dir dir, int[] mech, int[] pur)
        => dir == Dir.Cause
            ? tr.CauseSystem.Repertoire(Dir.Cause, mech, pur)
            : tr.EffectSystem.Repertoire(Dir.Effect, mech, pur);

    /// <summary>Probabilite de l'etat courant du purview (PyPhi : state_probability).</summary>
    ///
    /// Direction CAUSE : l'etat lu est celui d'AVANT la transition.
    /// Direction EFFECT : l'etat lu est celui d'APRES la transition.
    public static double StateProbability(Transition tr, Dir dir, Rep rep, int[] pur)
    {
        var purSet = new HashSet<int>(pur);
        var state = tr.StateOf(dir);
        int idx = 0;
        for (int k = 0; k < rep.P.Length; k++)
        {
            int node = rep.P[k];
            int s = purSet.Contains(node) ? state[node] : 0;
            idx |= s << k;
        }
        return rep.V[idx];
    }

    /// <summary>Probabilite du purview dans son etat courant, mecanisme donne.</summary>
    public static double Probability(Transition tr, Dir dir, int[] mech, int[] pur)
        => StateProbability(tr, dir, Repertoire(tr, dir, mech, pur), pur);

    /// <summary>Probabilite partitionnee : produit des deux moities de la partition.</summary>
    public static double PartitionedProbability(Transition tr, Dir dir, Part[] partition)
    {
        var r0 = Repertoire(tr, dir, partition[0].Mech, partition[0].Puv);
        var r1 = Repertoire(tr, dir, partition[1].Mech, partition[1].Puv);
        var produit = Phi.Multiply(r0, r1);
        var pur = partition[0].Puv.Concat(partition[1].Puv).Distinct().OrderBy(x => x).ToArray();
        return StateProbability(tr, dir, produit, pur);
    }

    // -----------------------------------------------------------------
    //  MIP, liens causaux, compte causal
    // -----------------------------------------------------------------

    /// <summary>Force alpha du mecanisme sur le purview (PyPhi : Transition.find_mip).</summary>
    public static AcRia FindMip(Transition tr, Dir dir, int[] mech, int[] pur, bool allowNeg = false)
    {
        double probability = Probability(tr, dir, mech, pur);
        // PyPhi leve une erreur de domaine sur log2(0) : ici l'etat est
        // traite comme nul (alpha = 0), sans changer aucun autre cas.
        if (probability <= 0.0)
            return new AcRia(0.0, dir, mech, pur, null, probability, 0.0, tr.Net.Labels);

        double alphaMin = double.PositiveInfinity;
        AcRia? meilleure = null;
        foreach (var partition in Sub.MipBipartitions(mech, pur))
        {
            double pp = PartitionedProbability(tr, dir, partition);
            double ratio = probability / pp;
            if (double.IsNaN(ratio)) continue;
            double alpha = Log2(ratio);
            // D'abord le zero : les causes et effets contraires ne comptent pas.
            if (Eq(alpha, 0) || (alpha < 0 && !allowNeg))
                return new AcRia(0.0, dir, mech, pur, partition, probability, pp, tr.Net.Labels);
            // Ensuite le plus proche de zero.
            if ((Math.Abs(alphaMin) - Math.Abs(alpha)) > Epsilon)
            {
                alphaMin = alpha;
                meilleure = new AcRia(alpha, dir, mech, pur, partition, probability, pp, tr.Net.Labels);
            }
        }
        return meilleure ?? new AcRia(0.0, dir, mech, pur, null, probability, 0.0, tr.Net.Labels);
    }

    /// <summary>Purviews candidats d'un mecanisme (PyPhi : potential_purviews).
    ///
    /// PyPhi 1.2.0 enchaine quatre filtres (`Subsystem.potential_purviews`,
    /// puis `Transition.potential_purviews`) : reducibilite par bloc sur la cm
    /// du RESEAU ; purview contenu dans les noeuds du sous-systeme ; reducibilite
    /// par bloc sur la cm DU SOUS-SYSTEME ; purview appartenant aux indices de
    /// purview de la direction.
    ///
    /// Le port lit ce second filtre sur la cm du systeme de la DIRECTION
    /// (`Transition.system[direction].cm` chez PyPhi), et non sur celle du
    /// systeme de cause : les deux matrices coincident tant que la coupe est
    /// nulle, et le choix de la direction prepare le cas d'une coupe reelle.
    ///
    /// Mesure contre l'organe (pyphi 1.2.0, transition PARTIELLE : reseau a
    /// 4 noeuds, le noeud D externe a la transition) : la coupe d'une
    /// `actual.Transition` est une `NullCut` (`cut_matrix` nulle), donc
    /// `apply_cut` laisse la cm inchangee -- `cause_system.cm`,
    /// `effect_system.cm` et `network.cm` sont la MEME matrice. Le second
    /// filtre de la bibliotheque ecarte alors 0 purview, exactement comme
    /// celui du port ; les deux Directions partagent la meme cm. Les ensembles
    /// de purviews candidats sont identiques des deux cotes sur les six couples
    /// (mecanisme, direction) mesures.
    ///
    /// PORTEE DE CETTE MESURE : elle vaut pour l'egalite du filtre sous
    /// `NullCut` (la coupe d'une transition PyPhi est nulle, donc les trois
    /// cm coincident) et pour les SIX couples (mecanisme, direction) mesures.
    /// Elle n'est PAS une preuve de parite du port sur l'ensemble des
    /// transitions : elle ne vaut pas pour une transition portant une coupe
    /// reelle, ni pour des couples (mecanisme, direction) non mesures.
    /// </summary>
    public static List<int[]> PotentialPurviews(Transition tr, Dir dir, int[] mech)
    {
        var reseau = tr.Net.Cm;
        // PyPhi : `Transition.system[direction].cm` -- le systeme de la
        // DIRECTION (cause pour CAUSE, effet pour EFFECT).
        var systeme = dir == Dir.Cause ? tr.CauseSystem.Cm : tr.EffectSystem.Cm;
        var indices = Enumerable.Range(0, tr.Net.N).ToArray();
        var noeuds = new HashSet<int>(tr.NodeIndices);
        var purviewIndices = new HashSet<int>(tr.PurviewIndices(dir));
        var res = new List<int[]>();
        foreach (var pur in Sub.Powerset(indices))
        {
            // Premier filtre : connectivite du reseau complet.
            if (Phi.BlockReducible(reseau, dir == Dir.Cause ? pur : mech,
                                              dir == Dir.Cause ? mech : pur)) continue;
            // Filtre : le purview est contenu dans le sous-systeme.
            if (!pur.All(noeuds.Contains)) continue;
            // Second filtre : la cm du sous-systeme. Chez PyPhi 1.2.0, la coupe
            // d'une `actual.Transition` etant nulle, cette cm vaut celle du
            // reseau : ce filtre n'ecarte rien de plus que le premier (mesure
            // contre pyphi 1.2.0 sur une transition partielle, 0 purge).
            if (Phi.BlockReducible(systeme, dir == Dir.Cause ? pur : mech,
                                              dir == Dir.Cause ? mech : pur)) continue;
            // Filtre : le purview appartient aux indices de purview de la direction.
            if (!pur.All(purviewIndices.Contains)) continue;
            res.Add(pur);
        }
        return res;
    }

    /// <summary>Lien causal maximalement irreductible (PyPhi : find_causal_link).</summary>
    public static CausalLink FindCausalLink(Transition tr, Dir dir, int[] mech)
    {
        var purviews = PotentialPurviews(tr, dir, mech);
        if (purviews.Count == 0)
            return new CausalLink(new AcRia(0.0, dir, mech, new int[0], null, 0.0, 0.0, tr.Net.Labels));
        AcRia? meilleure = null;
        foreach (var pur in purviews)
        {
            var ria = FindMip(tr, dir, mech, pur);
            if (meilleure is null || CompareAc(ria, meilleure) > 0) meilleure = ria;
        }
        return new CausalLink(meilleure!);
    }

    /// <summary>Ordre de PyPhi : alpha, puis taille du mecanisme, puis taille du purview.</summary>
    public static int CompareAc(AcRia a, AcRia b)
    {
        if (a.Alpha != b.Alpha) return a.Alpha < b.Alpha ? -1 : 1;
        if (a.Mech.Length != b.Mech.Length) return a.Mech.Length < b.Mech.Length ? -1 : 1;
        if (a.Pur.Length != b.Pur.Length) return a.Pur.Length < b.Pur.Length ? -1 : 1;
        return 0;
    }

    /// <summary>Tous les liens causaux d'une direction (PyPhi : directed_account).</summary>
    public static List<CausalLink> DirectedAccount(Transition tr, Dir dir)
    {
        var mechanisms = Sub.Powerset(tr.MechanismIndices(dir)).Where(m => m.Length > 0).ToList();
        var links = new List<CausalLink>();
        foreach (var mech in mechanisms)
        {
            var link = FindCausalLink(tr, dir, mech);
            if (link.Truthy) links.Add(link);
        }
        return links;
    }

    /// <summary>Compte causal complet : les causes, puis les effets (PyPhi : account).</summary>
    public static List<CausalLink> Account(Transition tr)
    {
        var links = DirectedAccount(tr, Dir.Cause);
        links.AddRange(DirectedAccount(tr, Dir.Effect));
        return links;
    }

    // -----------------------------------------------------------------
    //  Garde-fou : etat atteignable
    // -----------------------------------------------------------------

    /// <summary>Verifie que l'etat du systeme est atteignable (PyPhi : validate.state_reachable).</summary>
    ///
    /// Le test lui-meme est porte par l'organe `PyPhiBcl.cs`
    /// (`Phi.StateReachable`), partage avec le reste du moteur.
    public static void CheckStateReachable(Sub sub)
    {
        if (!Phi.StateReachable(sub))
            throw new InvalidOperationException("Etat inatteignable : " + Fmt.State(sub.State));
    }

    // -----------------------------------------------------------------
    //  Affichage
    // -----------------------------------------------------------------

    /// <summary>Un noeud ou un ensemble de noeuds, avec leurs etiquettes.</summary>
    public static string FmtNodes(int[] nodes, string[] labels)
    {
        if (nodes.Length == 0) return "[]";
        return "[" + string.Join(", ", nodes.Select(i => labels[i])) + "]";
    }

    /// <summary>Affichage d'un lien causal (equivalent de fmt_ac_ria).</summary>
    public static string FmtLink(CausalLink link)
    {
        var ria = link.Ria;
        string alpha = ria.Alpha.ToString("0.0###", CultureInfo.InvariantCulture);
        if (ria.Direction == Dir.Cause)
            return $"CausalLink\n  alpha = {alpha}  {FmtNodes(ria.Pur, ria.Labels)} <-- {FmtNodes(ria.Mech, ria.Labels)}";
        return $"CausalLink\n  alpha = {alpha}  {FmtNodes(ria.Mech, ria.Labels)} --> {FmtNodes(ria.Pur, ria.Labels)}";
    }
}
