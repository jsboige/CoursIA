#:sdk Aspire.AppHost.Sdk@13.4.6
using Aspire.Hosting;

// AppHost déclarant LA pile GenAI réelle du cluster — Epic #10473 *The
// Unexpected AI Stack: C#/.NET*, grain #10857 (suite du grain #10838).
//
// Deux typologies de ressources, parce que la pile réelle est exactement ça :
//
//  1. Endpoints EXTERNES — les services lourds, liés à une GPU, déjà démarrés
//     en production et volontairement SINGLETONS (on ne duplique pas 24 Go de
//     VRAM par worktree). Aspire les déclare comme chaînes de connexion : ils
//     deviennent des ressources de premier plan dans le dashboard, sans être
//     recréés.
//       - comfyui : génération d'images Qwen (po-2023, 127.0.0.1:8188)
//       - vllm    : LLM swift-1.5-27b auto-hébergé (ai-01, LAN :5002),
//                   endpoint OpenAI-compatible partagé par toute la flotte
//
//  2. Conteneur ORCHESTRABLE — le service léger de la même pile, lazy-load,
//     que `aspire run --isolated` peut dupliquer par worktree sans collision
//     de ports ni de conteneurs :
//       - whisper-api (faster-whisper large-v3-turbo, image locale buildée
//         depuis docker-configurations/services/whisper-api)
//
// Aucun secret en littéral : le service orchestré tourne avec AUTH_ENABLED=false
// (contrat auth_middleware.py), et les endpoints externes exigent leurs clés au
// moment de l'appel (notebook) — jamais dans ce fichier.

var builder = DistributedApplication.CreateBuilder(args);

// Remontee depuis le cwd : compter des ".." fixes depuis GenAiStackReel.AppHost
// (4 niveaux = MyIA.AI.Notebooks, pas la racine) a deja fait monter des
// bind mounts vides (module Python absent quand le montage est vide, #34402). La racine
// porte BOTH MyIA.AI.Notebooks et docker-configurations.
string FindRepoRoot()
{
    var dir = new DirectoryInfo(Directory.GetCurrentDirectory());
    while (dir != null
           && !(Directory.Exists(Path.Combine(dir.FullName, "MyIA.AI.Notebooks"))
                && Directory.Exists(Path.Combine(dir.FullName, "docker-configurations"))))
        dir = dir.Parent;
    return dir?.FullName ?? throw new DirectoryNotFoundException("racine du depot introuvable");
}
var repoRoot = FindRepoRoot();

// ── 1. Endpoints externes de la pile (référencés, pas recréés) ──────────
// La valeur passe par la configuration (ConnectionStrings:{nom}) : la
// surcharge à 2 arguments de AddConnectionString interprète le second comme
// un NOM de variable d'environnement, pas comme la valeur.
builder.Configuration["ConnectionStrings:comfyui"] = "http://127.0.0.1:8188";
// Endpoint vLLM lu dans l'environnement de l'AppHost (VLLM_BASE_URL, rendue
// depuis master.env), avec repli sur le .env GenAI du depot : le processus
// `aspire run` ne l'herite pas toujours (cas constate sur #34402 : AppHost
// refuse de demarrer, "VLLM_BASE_URL absente"). Jamais d'adresse privee codee
// en dur. La valeur de configuration porte deja le suffixe /v1 ; on ramene a
// la racine, comme dans le notebook.
string? VllmBaseUrlFromGenAiEnv()
{
    // Remontee depuis le cwd (le repertoire d'execution de l'AppHost n'est pas
    // garanti : compter des ".." fixes a deja rendu un .env introuvable) :
    // on cherche le premier .env GenAI au-dessus du point de depart.
    var dir = new DirectoryInfo(Directory.GetCurrentDirectory());
    while (dir != null)
    {
        var envPath = Path.Combine(dir.FullName, "MyIA.AI.Notebooks", "GenAI", ".env");
        if (File.Exists(envPath))
        {
            const string prefixe = "VLLM_BASE_URL=";
            return File.ReadLines(envPath)
                .Select(l => l.Trim())
                .FirstOrDefault(l => l.StartsWith(prefixe))
                ?[prefixe.Length..]?.Trim().Trim('"');
        }
        dir = dir.Parent;
    }
    return null;
}
var vllmBaseUrl = Environment.GetEnvironmentVariable("VLLM_BASE_URL")
    ?? VllmBaseUrlFromGenAiEnv()
    ?? throw new InvalidOperationException("VLLM_BASE_URL absente de l'environnement de l'AppHost et du .env GenAI : aucune adresse de repli n'est codee en dur.");
vllmBaseUrl = vllmBaseUrl.TrimEnd('/');
if (vllmBaseUrl.EndsWith("/v1", StringComparison.OrdinalIgnoreCase))
    vllmBaseUrl = vllmBaseUrl[..^3];
builder.Configuration["ConnectionStrings:vllm"] = vllmBaseUrl;
builder.AddConnectionString("comfyui");
builder.AddConnectionString("vllm");

// ── 2. Conteneur orchestrable (le représentant dupliquable de la pile) ──
var whisper = builder.AddContainer("whisper-api", "whisper-api-whisper-api")
    .WithContainerRuntimeArgs("--gpus", "all")
    .WithEnvironment("WHISPER_MODEL", "large-v3-turbo")
    .WithEnvironment("WHISPER_DEVICE", "cuda")
    .WithEnvironment("WHISPER_COMPUTE_TYPE", "int8_float16")
    .WithEnvironment("PRELOAD_MODEL", "false")
    .WithEnvironment("IDLE_TIMEOUT", "1200")
    .WithEnvironment("CUDA_VISIBLE_DEVICES", "1")   // RTX 3090 externe (regle freeze GPU du depot)
    .WithEnvironment("AUTH_ENABLED", "false")
    .WithBindMount(Path.Combine(repoRoot, "docker-configurations/services/shared"), "/app/shared", isReadOnly: true)
    .WithBindMount(Path.Combine(repoRoot, "docker-configurations/services/whisper-api/models"), "/app/models")
    .WithBindMount(Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".cache/huggingface"), "/home/appuser/.cache/huggingface")
    .WithHttpEndpoint(targetPort: 8190, name: "http");   // port hôte éphémère (--isolated)

builder.Build().Run();
