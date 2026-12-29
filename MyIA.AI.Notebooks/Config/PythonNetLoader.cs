// PythonNetLoader.cs -- choisit et charge le CPython de pythonnet, sous Windows, Linux et macOS.
//
// Un notebook C# le charge par un chemin relatif a son dossier, puis lui passe l'assembly
// pythonnet qu'il reference deja et le module Python dont il a besoin :
//
//     #r "nuget: pythonnet,3.1.0"
//     #load "../../Config/PythonNetLoader.cs"
//     using Python.Runtime;
//     PythonNetLoader.Initialize(typeof(PythonEngine).Assembly, "mealpy");
//
// Plusieurs modules se separent par des virgules ("statsmodels,sklearn") : l'interpreteur
// retenu doit les importer tous.
//
// Ordre de recherche :
//   1. PYTHONNET_PYDLL, s'il designe un fichier : cette bibliotheque, telle quelle. Sauf
//      python3.dll, DLL relais de Windows que pythonnet ne sait pas charger : ignoree ;
//   2. le premier interpreteur qui importe le module demande, dans une version de CPython
//      que la version chargee de pythonnet prend en charge. Les candidats sont les
//      installations standard de Windows (C:\Python3xx puis %LOCALAPPDATA%\Programs\Python,
//      la plus recente d'abord, puis conda), puis python3 et python du PATH, puis ceux que
//      liste `py -0p` sous Windows (installations connues du seul registre). L'interpreteur
//      retenu donne sa bibliotheque partagee (libpython .so sous Linux, .dylib sous macOS,
//      python3xx.dll sous Windows), son prefixe et son sys.path, environnement virtuel compris.
//
// Le fichier ne reference pas pythonnet : il passe par reflexion sur l'assembly recue.
// MyIA.AI.Notebooks.csproj, qui compile ce dossier, n'en depend donc pas.

#nullable enable

using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Text.Json;
using System.Text.RegularExpressions;
using System.Threading.Tasks;

public static class PythonNetLoader
{
    // Ce que l'interpreteur retenu transmet a pythonnet. Home et SysPath sont nuls quand la
    // bibliotheque vient de PYTHONNET_PYDLL : pythonnet les deduit alors lui-meme. Version
    // est nulle dans ce cas (l'interpreteur n'a pas ete sonde) ; les cellules pont
    // l'affichent a la place du chemin de la bibliotheque, qui est propre a la machine.
    public sealed record PythonRuntimeInfo(string Dll, string? Home, IReadOnlyList<string>? SysPath, string Source, Version? Version = null);

    // Execute par l'interpreteur candidat : importe les modules, puis decrit sa version, sa
    // bibliotheque partagee, son prefixe et son sys.path. Le Python de conda n'annonce que
    // libpython3.x.a, qui ne se charge pas, alors qu'il livre aussi libpython3.x.so : les noms
    // usuels de la bibliotheque partagee sont donc essayes apres ceux que Python declare.
    const string ProbeScript =
        "import importlib, json, os, sys, sysconfig\n" +
        "for m in sys.argv[1].split(','): importlib.import_module(m.strip())\n" +
        "v = sysconfig.get_config_var; lib = v('LIBDIR') or ''; mm = sys.version_info[:2]\n" +
        "c = [os.path.join(lib, n) for n in (v('INSTSONAME'), v('LDLIBRARY')) if n and not n.endswith('.a')]\n" +
        "c += [os.path.join(d, 'libpython%d.%d.' % mm + e) for d in (lib, os.path.join(sys.base_prefix, 'lib'))\n" +
        "      for e in ('so.1.0', 'so', 'dylib')]\n" +
        "c.append(os.path.join(sys.base_prefix, 'python%d%d.dll' % mm))\n" +
        "dll = next((p for p in c if os.path.isfile(p)), '')\n" +
        "print(json.dumps({'version': list(sys.version_info[:3]), 'dll': dll,\n" +
        "                  'home': sys.base_prefix, 'path': [p for p in sys.path if p]}))\n";

    // Paquets pip dont le nom differe du nom d'import.
    static readonly Dictionary<string, string> PipNames = new()
    {
        ["sklearn"] = "scikit-learn", ["PIL"] = "pillow", ["pysat"] = "python-sat",
        ["pyspiel"] = "open_spiel", ["automata"] = "automata-lib",
    };

    // Chemin d'interpreteur sur une ligne de `py -0p` : de la lettre de lecteur a python*.exe,
    // espaces compris ; l'etiquette de version et l'asterisque du defaut restent dehors.
    const string LauncherPathPattern = @"[A-Za-z]:\\.*\\python[\d.]*t?\.exe";

    // Trouve le CPython a charger pour un notebook qui a besoin de `module`.
    public static PythonRuntimeInfo Resolve(Assembly pythonnet, string module)
    {
        var configured = Environment.GetEnvironmentVariable("PYTHONNET_PYDLL");
        if (!string.IsNullOrWhiteSpace(configured) && File.Exists(configured)
            && !Path.GetFileName(configured).Equals("python3.dll", StringComparison.OrdinalIgnoreCase))
            return new PythonRuntimeInfo(configured, null, null, "PYTHONNET_PYDLL");

        var engine = pythonnet.GetType("Python.Runtime.PythonEngine", throwOnError: true)!;
        var isSupported = engine.GetMethod("IsSupportedVersion", new[] { typeof(Version) })!;
        var rejected = new List<string>();
        var withoutLibrary = new List<string>();
        foreach (var interpreter in CandidateInterpreters())
        {
            var probe = ProbeInterpreter(interpreter, module);
            if (probe == null) continue;
            var (info, version) = probe.Value;
            var supported = (bool)isSupported.Invoke(null, new object[] { version })!;
            if (supported && info.Dll.Length > 0) return info with { Version = version };
            if (supported) withoutLibrary.Add(DescribeMissingLibrary(interpreter, version));
            else rejected.Add($"{interpreter} ({version})");
        }

        var min = (Version)engine.GetProperty("MinSupportedVersion")!.GetValue(null)!;
        var max = (Version)engine.GetProperty("MaxSupportedVersion")!.GetValue(null)!;
        var range = $"{min.ToString(2)} a {max.ToString(2)}";
        var detail = rejected.Count == 0 ? "" : $" Versions hors de cette plage : {string.Join(", ", rejected)}.";
        if (withoutLibrary.Count > 0)
            throw new FileNotFoundException(
                $"{module} est installe, mais pythonnet charge la bibliotheque partagee de Python, introuvable pour "
                + $"{string.Join(" ; ", withoutLibrary)}.{detail}");
        var packages = string.Join(" ", module.Split(',').Select(m => m.Trim().Split('.')[0])
            .Select(m => PipNames.TryGetValue(m, out var package) ? package : m));
        throw new FileNotFoundException(
            $"Aucun CPython {range} n'importe {module} : pip install {packages}, ou definir PYTHONNET_PYDLL.{detail}");
    }

    // Un python3 en etat de marche n'a pas forcement sa bibliotheque partagee : Debian et Ubuntu
    // la livrent dans un paquet a part, que ni python3 ni python3-venv n'installent.
    static string DescribeMissingLibrary(string interpreter, Version version)
    {
        var name = $"{interpreter} ({version})";
        return OperatingSystem.IsLinux()
            ? $"{name} (Debian, Ubuntu : sudo apt install libpython{version.ToString(2)})"
            : name;
    }

    // Charge le CPython retenu dans pythonnet. Sans effet si le moteur tourne deja
    // (cellule re-executee) : renvoie alors null, meme si `module` differe du premier appel.
    // Un noyau ne charge qu'un seul Python : demander au premier appel tous les modules utiles.
    public static PythonRuntimeInfo? Initialize(Assembly pythonnet, string module)
    {
        var engine = pythonnet.GetType("Python.Runtime.PythonEngine", throwOnError: true)!;
        if ((bool)engine.GetProperty("IsInitialized")!.GetValue(null)!) return null;

        var info = Resolve(pythonnet, module);
        if (OperatingSystem.IsWindows()) AddDependencyDirectoriesToPath(info.Dll);
        pythonnet.GetType("Python.Runtime.Runtime", throwOnError: true)!
            .GetProperty("PythonDLL")!.SetValue(null, info.Dll);
        if (info.Home != null) engine.GetProperty("PythonHome")!.SetValue(null, info.Home);
        engine.GetMethod("Initialize", Type.EmptyTypes)!.Invoke(null, null);

        if (info.SysPath != null)
        {
            // Le sys.path de l'interpreteur sonde, environnement virtuel compris.
            var gil = (IDisposable)pythonnet.GetType("Python.Runtime.Py", throwOnError: true)!
                .GetMethod("GIL", Type.EmptyTypes)!.Invoke(null, null)!;
            using (gil)
            {
                var code = "import sys\nsys.path[:] = " + JsonSerializer.Serialize(info.SysPath) + "\n";
                engine.GetMethod("RunSimpleString", new[] { typeof(string) })!.Invoke(null, new object[] { code });
            }
        }
        return info;
    }

    // Installations standard de Windows d'abord, puis python3 et python du PATH, puis
    // ceux que connait le lanceur py.
    static IEnumerable<string> CandidateInterpreters()
    {
        if (OperatingSystem.IsWindows())
        {
            var roots = new List<string>();
            roots.AddRange(PythonDirectories(@"C:\"));
            // Installation all-users de python.org (cf #20270) : le programme d'installation
            // standard depose Python 3.x dans C:\Program Files\Python3xx. Cas mesure sur
            // myia-po-2027 ou Python 3.13.15 + mealpy 3.0.2 y vivent, et la sonde ne
            // trouvait aucun interpreteur compatible -> pythonnet retombait sur le venv
            // du projet (Python 3.14) et le carnets .NET mouraient sur l'ABI numpy.
            //
            // On passe la RACINE (ProgramFiles / ProgramFilesX86) a `PythonDirectories`
            // car la fonction enumere ses ENFANTS matchant `Python3*` (cf l. 145-152).
            // Le tri par minor decroissant et la garde `Directory.Exists` font le reste :
            // Python313 apparait avant Python312 sans qu'il faille l'enumerer a la main.
            var programFiles = Environment.GetFolderPath(Environment.SpecialFolder.ProgramFiles);
            if (!string.IsNullOrWhiteSpace(programFiles))
                roots.AddRange(PythonDirectories(programFiles));
            var programFilesX86 = Environment.GetFolderPath(Environment.SpecialFolder.ProgramFilesX86);
            if (!string.IsNullOrWhiteSpace(programFilesX86))
                roots.AddRange(PythonDirectories(programFilesX86));
            var localAppData = Environment.GetEnvironmentVariable("LOCALAPPDATA");
            if (!string.IsNullOrWhiteSpace(localAppData))
                roots.AddRange(PythonDirectories(Path.Combine(localAppData, "Programs", "Python")));
            var home = Environment.GetFolderPath(Environment.SpecialFolder.UserProfile);
            roots.AddRange(new[] {
                Path.Combine(home, "miniconda3"), Path.Combine(home, "anaconda3"),
                @"C:\ProgramData\miniconda3", @"C:\ProgramData\anaconda3" });
            if (!string.IsNullOrWhiteSpace(localAppData))
                roots.AddRange(new[] {
                    Path.Combine(localAppData, "miniconda3"), Path.Combine(localAppData, "anaconda3") });
            roots.AddRange(new[] { Path.Combine(home, "miniforge3"), Path.Combine(home, "mambaforge") });
            foreach (var root in roots)
            {
                var exe = Path.Combine(root, "python.exe");
                if (File.Exists(exe)) yield return exe;
            }
        }
        yield return "python3";
        yield return "python";
        if (OperatingSystem.IsWindows())
            foreach (var exe in LauncherInterpreters()) yield return exe;
    }

    // Interpreteurs que liste `py -0p`, une ligne par version installee. Vide sans lanceur.
    static IEnumerable<string> LauncherInterpreters()
    {
        try
        {
            var psi = new ProcessStartInfo("py", "-0p")
            { RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false };
            using var process = Process.Start(psi);
            if (process == null) return Array.Empty<string>();
            var stdout = process.StandardOutput.ReadToEndAsync();
            var stderr = process.StandardError.ReadToEndAsync();
            if (!process.WaitForExit(15_000)) { KillAndDrain(process, stdout, stderr); return Array.Empty<string>(); }
            return ParseLauncherList(stdout.Result);
        }
        catch (System.ComponentModel.Win32Exception) { return Array.Empty<string>(); }
    }

    // Arrete un processus trop long, puis attend la fin de ses lectures : la mort du processus
    // ferme ses flux. L'attente est bornee, un petit-fils detache pouvant garder un flux ouvert.
    static void KillAndDrain(Process process, params Task[] reads)
    {
        process.Kill(entireProcessTree: true);
        try { Task.WaitAll(reads, 5_000); }
        catch (AggregateException) { }   // flux ferme pendant la lecture : sa sortie n'est pas utilisee
    }

    static IEnumerable<string> ParseLauncherList(string output) =>
        output.Split('\n').Select(line => Regex.Match(line, LauncherPathPattern))
            .Where(match => match.Success).Select(match => match.Value).ToArray();

    // Dossiers Python3xx de `root`, la version la plus recente d'abord (Python313 avant Python39).
    static IEnumerable<string> PythonDirectories(string root)
    {
        try
        {
            return Directory.Exists(root)
                ? Directory.GetDirectories(root, "Python3*").OrderByDescending(p => MinorVersion(Path.GetFileName(p))).ToArray()
                : Array.Empty<string>();
        }
        catch (Exception e) when (e is UnauthorizedAccessException || e is IOException)
        {
            return Array.Empty<string>();
        }
    }

    static int MinorVersion(string directoryName)
    {
        var digits = new string(directoryName.Skip("Python3".Length).TakeWhile(char.IsDigit).ToArray());
        return int.TryParse(digits, out var minor) ? minor : -1;
    }

    // Null si l'interpreteur est absent ou n'importe pas `module`. Info.Dll est vide si la
    // bibliotheque partagee est introuvable.
    static (PythonRuntimeInfo Info, Version Version)? ProbeInterpreter(string interpreter, string module)
    {
        try
        {
            var psi = new ProcessStartInfo(interpreter)
            { RedirectStandardOutput = true, RedirectStandardError = true, UseShellExecute = false };
            foreach (var arg in new[] { "-c", ProbeScript, module }) psi.ArgumentList.Add(arg);
            using var process = Process.Start(psi);
            if (process == null) return null;
            // Lectures asynchrones : un interpreteur bloque ne doit pas bloquer la cellule.
            var stdout = process.StandardOutput.ReadToEndAsync();
            var stderr = process.StandardError.ReadToEndAsync();   // draine stderr sans le lire
            if (!process.WaitForExit(120_000)) { KillAndDrain(process, stdout, stderr); return null; }
            if (process.ExitCode != 0) return null;

            var json = JsonDocument.Parse(stdout.Result).RootElement;
            var dll = json.GetProperty("dll").GetString() ?? "";
            var v = json.GetProperty("version").EnumerateArray().Select(e => e.GetInt32()).ToArray();
            var sysPath = json.GetProperty("path").EnumerateArray().Select(e => e.GetString() ?? "").ToArray();
            var info = new PythonRuntimeInfo(dll, json.GetProperty("home").GetString(), sysPath, interpreter);
            return (info, new Version(v[0], v[1], v[2]));
        }
        catch (System.ComponentModel.Win32Exception) { return null; }   // interpreteur absent
        catch (JsonException) { return null; }                          // sortie inattendue
    }

    // Windows : les DLL dont depend python3xx.dll (ssl, ffi, zlib sous conda) doivent etre
    // trouvables avant le chargement. Memes dossiers que `conda activate`, plus DLLs.
    static void AddDependencyDirectoriesToPath(string dll)
    {
        var root = Path.GetDirectoryName(dll);
        if (string.IsNullOrEmpty(root)) return;
        var directories = new[] {
                root,
                Path.Combine(root, "Library", "mingw-w64", "bin"),
                Path.Combine(root, "Library", "usr", "bin"),
                Path.Combine(root, "Library", "bin"),
                Path.Combine(root, "Scripts"),
                Path.Combine(root, "bin"),
                Path.Combine(root, "DLLs") }
            .Where(Directory.Exists);
        var current = Environment.GetEnvironmentVariable("PATH") ?? "";
        Environment.SetEnvironmentVariable("PATH", string.Join(Path.PathSeparator, directories.Append(current)));
    }
}
