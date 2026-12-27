// BoucleRevisable.cs -- jumeau C# de boucle_revisable.py.
//
// Boucle deterministe : observation, planification et revision de disponibilite. Le planificateur
// est celui du module Python : Fast Downward, appele par l'organe de la serie SymbolicAI/Planners
// (FastDownwardBackend.cs). La mise a jour remplace une croyance factuelle, ce n'est pas un
// operateur de revision AGM. Aucune graine aleatoire n'est utilisee.
//
// Un notebook du dossier CaseStudies charge les deux fichiers, dans cet ordre :
//
//     #load "../SymbolicAI/Planners/FastDownwardBackend.cs"
//     #load "BoucleRevisable.cs"

#nullable enable

using System;
using System.Collections.Generic;
using System.Linq;
using System.Text.Json;
using System.Text.RegularExpressions;

public sealed record Etape(string Machine, string Tache);

public abstract record Evenement;
public sealed record Observation(IReadOnlyList<string> Monde, IReadOnlyList<string> Croyance) : Evenement;
public sealed record Tentative(string Machine, string Tache, bool Succes) : Evenement;
public sealed record Revision(IReadOnlyList<string> CroyanceApres, IReadOnlyList<Etape> PlanRevise) : Evenement;

public sealed record Mesure(bool Revise, int Terminees, int Total, int AppelsPlanificateur,
    int Tentatives, IReadOnlyList<Evenement> Evenements);

public static class BoucleRevisable
{
    public const string Domaine = @"(define (domain atelier)
 (:requirements :strips :typing :negative-preconditions)
 (:types machine job)
 (:predicates (available ?m - machine) (capable ?m - machine ?j - job)
              (ready ?j - job) (unlocks ?j - job ?next - job)
              (done ?j - job))
 (:action execute :parameters (?m - machine ?j - job ?next - job)
  :precondition (and (available ?m) (capable ?m ?j) (ready ?j)
                     (unlocks ?j ?next) (not (done ?j)))
  :effect (and (done ?j) (ready ?next))))";

    static readonly Regex LignePlan = new Regex(
        @"^execute (m[123]) (j[1234]) (j[1234]) \(1\)$", RegexOptions.Multiline);

    public static readonly IReadOnlyList<string> Taches = new[] { "j1", "j2", "j3", "j4" };

    public static readonly IReadOnlyDictionary<string, IReadOnlyList<string>> Capacites =
        new SortedDictionary<string, IReadOnlyList<string>>(StringComparer.Ordinal)
        {
            ["m1"] = new[] { "j1", "j2", "j3", "j4" },
            ["m2"] = new[] { "j2", "j4" },
            ["m3"] = new[] { "j3" },
        };

    // Interroge le planificateur reel et refuse un plan incomplet.
    // Les taches restantes doivent former un suffixe de la chaine j1 -> j4.
    public static List<Etape> Resoudre(IEnumerable<string> disponibles, IEnumerable<string> restantes)
    {
        var croyance = new SortedSet<string>(disponibles, StringComparer.Ordinal);
        var taches = new SortedSet<string>(restantes, StringComparer.Ordinal);
        if (taches.Count == 0 || !taches.IsSubsetOf(Taches)
            || !taches.SetEquals(Taches.Where(t => string.CompareOrdinal(t, taches.Min) >= 0)))
            throw new ArgumentException("Les tâches restantes doivent être un suffixe non vide");
        if (!croyance.IsSubsetOf(Capacites.Keys))
            throw new ArgumentException("Machine inconnue");

        var init = string.Join(" ", croyance.Select(m => $"(available {m})"));
        init += " " + string.Join(" ", Capacites.SelectMany(c => c.Value.Select(j => $"(capable {c.Key} {j})")));
        init += " (unlocks j1 j2) (unlocks j2 j3) (unlocks j3 j4) (unlocks j4 j4)";
        init += " " + string.Join(" ", Taches.Except(taches).Select(j => $"(done {j})"));
        init += $" (ready {taches.Min})";
        var buts = string.Join(" ", taches.Select(j => $"(done {j})"));
        var probleme = $@"(define (problem essai) (:domain atelier)
     (:objects m1 m2 m3 - machine j1 j2 j3 j4 - job)
     (:init {init}) (:goal (and {buts})))";

        using var reponse = JsonDocument.Parse(
            FastDownwardBackend.PlanJson(Domaine, probleme, "astar(lmcut())", 60));
        var racine = reponse.RootElement;
        if (racine.GetProperty("returncode").GetInt32() != 0)
            throw new InvalidOperationException(
                $"Échec Fast Downward : {racine.GetProperty("stderr").GetString()}");

        // Le pilote local ecrit des fins de ligne Windows : sans cette normalisation, l'ancre $
        // de l'expression reguliere ne s'applique a aucune ligne du plan.
        var sortie = (racine.GetProperty("stdout").GetString() ?? "").Replace("\r\n", "\n");
        var lignes = LignePlan.Matches(sortie)
            .Select(m => (Machine: m.Groups[1].Value, Tache: m.Groups[2].Value, Suivante: m.Groups[3].Value))
            .ToList();
        if (!lignes.Select(l => l.Tache).SequenceEqual(taches))
            throw new InvalidOperationException("Plan absent, incomplet ou contraire aux précédences");
        if (lignes.Any(l => l.Suivante != $"j{Math.Min(int.Parse(l.Tache.Substring(1)) + 1, 4)}"))
            throw new InvalidOperationException("Successeur de tâche invalide");
        if (lignes.Any(l => !croyance.Contains(l.Machine) || !Capacites[l.Machine].Contains(l.Tache)))
            throw new InvalidOperationException("Plan incompatible avec les croyances");
        return lignes.Select(l => new Etape(l.Machine, l.Tache)).ToList();
    }

    // Joue un bras independant ; le monde change apres la premiere action.
    public static Mesure Executer(bool revise)
    {
        IReadOnlyList<string> croyance = new[] { "m1" };
        var monde = new SortedSet<string>(StringComparer.Ordinal) { "m1" };
        var restantes = new SortedSet<string>(Taches, StringComparer.Ordinal);
        var evenements = new List<Evenement> { new Observation(monde.ToList(), croyance) };
        var etapes = Resoudre(croyance, restantes);
        var appels = 1;

        var premiere = etapes[0];
        etapes.RemoveAt(0);
        if (!monde.Contains(premiere.Machine) || !restantes.Contains(premiere.Tache))
            throw new InvalidOperationException("Première action invalide");
        restantes.Remove(premiere.Tache);
        evenements.Add(new Tentative(premiere.Machine, premiere.Tache, true));

        monde = new SortedSet<string>(StringComparer.Ordinal) { "m2", "m3" };
        evenements.Add(new Observation(monde.ToList(), croyance));
        if (revise)
        {
            croyance = monde.ToList();
            etapes = Resoudre(croyance, restantes);
            appels++;
            evenements.Add(new Revision(croyance, etapes));
        }

        foreach (var (machine, tache) in etapes)
        {
            var succes = monde.Contains(machine) && restantes.Contains(tache)
                && tache == restantes.Min && Capacites[machine].Contains(tache);
            if (succes) restantes.Remove(tache);
            evenements.Add(new Tentative(machine, tache, succes));
        }
        return new Mesure(revise, Taches.Count - restantes.Count, Taches.Count, appels,
            evenements.OfType<Tentative>().Count(), evenements);
    }
}
