#nullable enable
// ---------------------------------------------------------------------------
//  VoiBcl.cs — la valeur de l'information (EVPI / EVSI) en BCL, partagee par
//  les jumeaux C# de la serie ICT.
//
//  Provenance : rendu C# de l'organe Python `ict/voi.py`
//  (MyIA.AI.Notebooks/IIT/ICT-Series/ict/voi.py), extrait dans un fichier
//  partage pour etre charge par `#load` depuis plusieurs carnets sans
//  duplication — meme precede que `PyPhiBcl.cs` pour le moteur PyPhi.
//
//  L'algorithme reprend celui de l'organe Python, formule close-form de
//  Howard : EVPI = sum_e p(e) max_a U(e,a) - max_a sum_e p(e) U(e,a) ;
//  EVSI = sum_j P(signal=j) max_a E[U | signal=j, action=a] - EU sans info.
//  L'ordre des operations est celui de l'organe Python (meme somme, meme
//  produit) : les valeurs affichees sont identiques a la precision du double.
//
//  Contenu :
//  1. le probleme de decision (`DecisionProblem`) et ses validations ;
//  2. les grandeurs howardiennes (EU, EVPI, EVSI, EVSI net, politique
//     d'observation) et le resume de decision ;
//  3. la tolerance de frontiere `BorderRelTol` (indifference exacte).
//
//  Zero dependance : BCL seule (aucun NuGet, aucun reseau).
// ---------------------------------------------------------------------------
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;

/// <summary>Culture invariante epinglee : le point decimal des sorties ne depend pas
/// de la machine. L'initialiseur de module s'execute au chargement du fichier
/// (un fichier charge par `#load` ne doit pas porter d'instruction de niveau
/// superieur).</summary>
public static class CultureGlobaleVoi
{
    [System.Runtime.CompilerServices.ModuleInitializer]
    public static void Epingler()
    {
        CultureInfo.DefaultThreadCurrentCulture = CultureInfo.InvariantCulture;
        CultureInfo.DefaultThreadCurrentUICulture = CultureInfo.InvariantCulture;
    }
}

/// <summary>Probleme de decision statique : etats x actions, avec utilite et prior.
/// Equivalent de `ict.voi.DecisionProblem`.</summary>
public sealed class DecisionProblem
{
    /// <summary>Noms des etats possibles du monde.</summary>
    public readonly string[] States;

    /// <summary>Distribution a priori sur les etats (somme a 1).</summary>
    public readonly double[] Prior;

    /// <summary>Noms des actions disponibles.</summary>
    public readonly string[] Actions;

    /// <summary>Matrice d'utilite `U[etat, action]`.</summary>
    public readonly double[,] Utility;

    public int NStates => States.Length;

    public int NActions => Actions.Length;

    public DecisionProblem(string[] states, double[] prior, string[] actions, double[,] utility)
    {
        if (states is null || prior is null || actions is null || utility is null)
            throw new ArgumentException("states, prior, actions et utility sont obligatoires.");
        if (states.Length != prior.Length)
            throw new ArgumentException(
                $"prior.Length={prior.Length} incompatible avec len(states)={states.Length}.");
        if (utility.GetLength(0) != states.Length || utility.GetLength(1) != actions.Length)
            throw new ArgumentException(
                $"utility shape=({utility.GetLength(0)},{utility.GetLength(1)}) incompatible avec "
                + $"(n_states={states.Length}, n_actions={actions.Length}).");
        if (prior.Any(p => p < 0))
            throw new ArgumentException("prior doit etre >= 0 partout.");
        double somme = prior.Sum();
        if (!Voi.Proche(somme, 1.0))
            throw new ArgumentException($"prior doit sommer a 1, recu {somme}.");
        States = (string[])states.Clone();
        Prior = (double[])prior.Clone();
        Actions = (string[])actions.Clone();
        Utility = (double[,])utility.Clone();
    }
}

/// <summary>La valeur de l'information (Howard) : EVPI, EVSI, EVSI net et la
/// politique d'observation de l'animat. Equivalent de `ict.voi`.</summary>
public static class Voi
{
    /// <summary>Tolerance relative de la frontiere d'indifference `c* = EVSI`.
    /// Meme valeur que `ict.voi.BORDER_REL_TOL` : un residu flottant ne doit
    /// pas trancher une indifference exacte (mesure fondatrice : revue #21627).</summary>
    public const double BorderRelTol = 1e-9;

    /// <summary>Comparaison avec la tolerance de NumPy (`np.isclose`, rtol 1e-5,
    /// atol 1e-9) : l'organe Python compare les sommes a 1 avec cette
    /// tolerance, le port doit la reproduire a l'identique.</summary>
    public static bool Proche(double a, double b)
        => Math.Abs(a - b) <= 1e-9 + 1e-5 * Math.Abs(b);

    /// <summary>EU de chaque action sous le prior : `EU[a] = sum_e prior[e] * U[e, a]`.</summary>
    public static double[] ExpectedUtilityPerAction(DecisionProblem problem)
    {
        var eu = new double[problem.NActions];
        for (int a = 0; a < problem.NActions; a++)
        {
            double somme = 0.0;
            for (int e = 0; e < problem.NStates; e++) somme += problem.Prior[e] * problem.Utility[e, a];
            eu[a] = somme;
        }
        return eu;
    }

    /// <summary>Meilleure action sans observation supplementaire : `(EU_max, nom)`.
    /// En cas d'egalite, le premier maximump l'emporte (comme `np.argmax`).</summary>
    public static (double Eu, string Action) OptimalActionWithoutInfo(DecisionProblem problem)
    {
        var eu = ExpectedUtilityPerAction(problem);
        int meilleur = 0;
        for (int a = 1; a < eu.Length; a++) if (eu[a] > eu[meilleur]) meilleur = a;
        return (eu[meilleur], problem.Actions[meilleur]);
    }

    /// <summary>EVPI : le plafond theorique de la valeur d'une observation.</summary>
    public static double Evpi(DecisionProblem problem)
    {
        var eu = ExpectedUtilityPerAction(problem);
        double euConst = eu.Max();
        double euParfait = 0.0;
        for (int e = 0; e < problem.NStates; e++)
        {
            double maxEtat = double.NegativeInfinity;
            for (int a = 0; a < problem.NActions; a++)
                if (problem.Utility[e, a] > maxEtat) maxEtat = problem.Utility[e, a];
            euParfait += problem.Prior[e] * maxEtat;
        }
        return euParfait - euConst;
    }

    /// <summary>EVSI : valeur d'un test imparfait decrit par sa matrice de
    /// vraisemblance `L[etat, outcome] = P(outcome | etat)`.</summary>
    public static double Evsi(DecisionProblem problem, double[,] likelihood)
    {
        int nEtats = problem.NStates;
        int nOutcomes = likelihood.GetLength(1);
        if (likelihood.GetLength(0) != nEtats)
            throw new ArgumentException(
                $"likelihood.GetLength(0)={likelihood.GetLength(0)} doit valoir len(states)={nEtats}.");
        if (nOutcomes < 1)
            throw new ArgumentException("likelihood doit avoir au moins 1 colonne (outcome).");
        for (int e = 0; e < nEtats; e++)
        {
            double somme = 0.0;
            for (int j = 0; j < nOutcomes; j++)
            {
                if (likelihood[e, j] < 0)
                    throw new ArgumentException("likelihood doit etre >= 0 partout.");
                somme += likelihood[e, j];
            }
            if (!Proche(somme, 1.0))
                throw new ArgumentException(
                    $"chaque ligne de likelihood doit sommer a 1 (P(outcome | etat)), ligne {e} = {somme}.");
        }

        double euSans = OptimalActionWithoutInfo(problem).Eu;
        double euAvec = 0.0;
        for (int j = 0; j < nOutcomes; j++)
        {
            double pOutcome = 0.0;
            for (int e = 0; e < nEtats; e++) pOutcome += problem.Prior[e] * likelihood[e, j];
            if (pOutcome < 1e-12) continue;   // outcome de vraisemblance marginale : neglige
            double[] posterior = new double[nEtats];
            for (int e = 0; e < nEtats; e++) posterior[e] = problem.Prior[e] * likelihood[e, j] / pOutcome;
            double[] euParAction = new double[problem.NActions];
            for (int a = 0; a < problem.NActions; a++)
            {
                double somme = 0.0;
                for (int e = 0; e < nEtats; e++) somme += posterior[e] * problem.Utility[e, a];
                euParAction[a] = somme;
            }
            euAvec += pOutcome * euParAction.Max();
        }
        return euAvec - euSans;
    }

    /// <summary>`net` depasse-t-il la frontiere, a la tolerance relative pres ?
    /// Meme regle que `ict.voi._above_border`.</summary>
    public static bool AboveBorder(double net, double cost)
        => net > BorderRelTol * Math.Max(1.0, Math.Abs(cost));

    /// <summary>EVSI net : EVSI moins le cout d'observation.</summary>
    public static double EvsiNet(DecisionProblem problem, double[,] likelihood, double cost)
    {
        if (cost < 0) throw new ArgumentException($"cout doit etre >= 0, recu {cost}.");
        return Evsi(problem, likelihood) - cost;
    }

    /// <summary>Politique d'observation de l'animat : observe-t-il ?</summary>
    public static bool ObservationIsWorthwhile(DecisionProblem problem, double[,] likelihood, double cost)
        => AboveBorder(EvsiNet(problem, likelihood, cost), cost);

    /// <summary>Resume de la decision de l'animat : toutes les grandeurs
    /// howardiennes + la politique recommandee (equivalent de
    /// `ict.voi.animat_decision_summary`).</summary>
    public static Dictionary<string, object> AnimatDecisionSummary(
        DecisionProblem problem, double[,] likelihood, double cost)
    {
        var (euNo, bestNo) = OptimalActionWithoutInfo(problem);
        double e = Evpi(problem);
        double s = Evsi(problem, likelihood);
        double sn = s - cost;
        return new Dictionary<string, object>
        {
            ["eu_no_info"] = euNo,
            ["best_no_info"] = bestNo,
            ["evpi"] = e,
            ["evsi"] = s,
            ["evsi_net"] = sn,
            ["observe"] = AboveBorder(sn, cost),
        };
    }
}
