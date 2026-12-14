# Aspire — orchestrer notre pile GenAI en C#

Dossier des grains **#10838** et **#10857** de l'Epic **#10473** — *The Unexpected AI Stack: C#/.NET*,
et des grains 1-3 de la digestion **#11516** (Parts 3-5 de la même série).
Ligne de parité #10838 : « **Isolation de ports par worktree** : à la main →
**`aspire run --isolated`** ». Ligne de parité #10857 : « **Modéliser la pile
réelle multi-machines dans un AppHost unique** : endpoints externes référencés
(ComfyUI, vLLM) + conteneurs orchestrables (whisper-api) ». Grain 2 #11516 :
« **Tests d'intégration modernes** : Testcontainers + TUnit + rollback — le
paradigme de test absent du dépôt, démontré réel ».

Le résiduel déclaré de l'axe **Copilot SDK** (« Aspire AppHost integration »,
registre [des axes distillables](distilled-axes-registry.md)) est soldé par le
grain **#22388** : le harness du notebook 09 devient une ressource d'un graphe
orchestré (notebook 11).

## Comment lire ce README (Découverte)

- **Vous n'avez jamais utilisé Aspire** : commencez par le notebook 01 — il montre le geste minimal (`aspire run --isolated`), ce que l'orchestrateur sait faire de la pile, et ce que coûte une seconde instance.
- **Vous voulez de la production .NET, pas de l'orchestration** : les notebooks 03, 04 et 05 (observabilité, agent streaming, tests d'intégration) se lisent seuls, sans AppHost et sans Docker.
- **Vous voulez l'axe Copilot SDK** : les notebooks 09 et 11 forment la paire — le harness seul, puis le harness Piloté par un graphe Aspire.
- **Vous cherchez la place de cet axe** : le registre des axes de la série est dans [distilled-axes-registry.md](distilled-axes-registry.md), le voisinage dans le [README de la section .NET](../README.md).

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 01 | [Aspire-Orchestration-GenAi](01-Aspire-Orchestration-GenAi.ipynb) | Lancer deux instances isolées d'un AppHost Aspire (`aspire run --isolated`), interroger l'orchestrateur (`describe`, `logs`), et faire transcrire réellement un audio par le service orchestré. | Découverte | [Intégrations .NET](../README.md) |
| 02 | [Aspire-GenAiStack-Reel](02-Aspire-GenAiStack-Reel.ipynb) | Le même montage appliqué à la pile réelle : deux instances isolées, et des appels traversants authentifiés vers vLLM et ComfyUI. | Découverte | [Intégrations .NET](../README.md) |
| 03 | [Aspire-Observabilite](03-Aspire-Observabilite.ipynb) | L'observabilité .NET sans AppHost : Serilog en logs structurés, OpenTelemetry en `ActivitySource` et spans, instrumentation call-site, corrélation log ↔ trace, boucle fermée OTLP. | Découverte | [Intégrations .NET](../README.md) |
| 04 | [Aspire-Streaming-Agent](04-Aspire-Streaming-Agent.ipynb) | Le pattern agent streaming : canaux `System.Threading.Channels` avec backpressure, `BackgroundService` pour le cycle de vie, minimal API typée. | Découverte | [Intégrations .NET](../README.md) |
| 05 | [Aspire-Tests-Integration](05-Aspire-Tests-Integration.ipynb) | Les tests d'intégration modernes : TUnit et Microsoft Testing Platform, Testcontainers Postgres jetable, isolation par rollback transactionnel. | Recherche | [Intégrations .NET](../README.md) |
| 06 | [Aspire-GardeFous-Roslyn](06-Aspire-GardeFous-Roslyn.ipynb) | Les analyseurs Roslyn comme garde-fous du code d'agent : un `DiagnosticAnalyzer` qui bloque les blocages synchrones, et un vérificateur de verdicts par compilation en mémoire. | Recherche | [Intégrations .NET](../README.md) |
| 07 | [Aspire-SemanticFleet-MultiConnector](07-Aspire-SemanticFleet-MultiConnector.ipynb) | Le MultiConnector de `semantic-fleet` ré-instrumenté sous OpenTelemetry : vetting des connecteurs, offload par signature, coalescence de file, debounce. | Recherche | [Intégrations .NET](../README.md) |
| 08 | [Aspire-AsyncFFI-Dotnet](08-Aspire-AsyncFFI-Dotnet.ipynb) | L'asynchrone aux frontières natives : P/Invoke et reverse P/Invoke, pont `TaskCompletionSource`, durées de vie, et la famine mesurée côté natif. | Recherche | [Intégrations .NET](../README.md) |
| 09 | [Aspire-Harness-CopilotSdk](09-Aspire-Harness-CopilotSdk.ipynb) | Le harness des Copilot coding agents en C# : runtime embarqué, auth héritée de la session `gh`, catalogue des modèles servis, tour complet et cycle de vie des événements. | Recherche | [Intégrations .NET](../README.md) |
| 10 | [Aspire-AppHost-Frontend](10-Aspire-AppHost-Frontend.ipynb) | Orchestrer un dev-server Vite/pnpm comme ressource de l'AppHost : paysage NuGet mesuré, primitive `AddExecutable`, résolution de commande, sondes HTTP réelles. | Recherche | [Intégrations .NET](../README.md) |
| 11 | [Aspire-Copilot-Harness-AppHost](11-Aspire-Copilot-Harness-AppHost.ipynb) | Le harness des Copilot devient une ressource d'un graphe Aspire : mode `serve`, port proxy dynamique, configuration observable, arrêt de l'orchestrateur. | Recherche | [Intégrations .NET](../README.md) |

## Projets et annexes

| Élément | Rôle |
|---|---|
| [`GenAiStack.AppHost/apphost.cs`](GenAiStack.AppHost/apphost.cs) | AppHost Aspire (SDK file-based `#:sdk Aspire.AppHost.Sdk@13.4.6`) orchestrant **notre** service GenAI réel — whisper-api (image locale buildée depuis `docker-configurations/services/whisper-api`) |
| [`GenAiStack.AppHost-wt2/apphost.cs`](GenAiStack.AppHost-wt2/apphost.cs) | **Copie identique** — joue le rôle du deuxième worktree pour la démonstration d'isolation de ports |
| [`GenAiStackReel.AppHost/apphost.cs`](GenAiStackReel.AppHost/apphost.cs) | AppHost du grain **#10857** : la **pile réelle** — comfyui (po-2023:8188) et vllm (ai-01:5002) déclarés comme `ConnectionStrings` (référencés, jamais recréés), plus le conteneur whisper-api orchestrable |
| [`GenAiStackReel.AppHost-wt2/apphost.cs`](GenAiStackReel.AppHost-wt2/apphost.cs) | Copie pour la 2e instance isolée |
| [`StreamingAgent.App/`](StreamingAgent.App/) | Projet .NET 10 du notebook 04 : un service d'agent réel (BackgroundService + Channels) exposé par des endpoints typés `/health`, `/greet`, `/stream` |
| [`IntegrationTests/`](IntegrationTests/) | Projet de tests auto-contenu (TUnit 1.65 + Testcontainers.PostgreSql 4.14 + EF Core 10 sur `net10.0`) : `dotnet test` démarre un vrai Postgres 18, 5/5 tests verts, conteneur auto-purgé |
| [`AgentGuard.Analyzers/`](AgentGuard.Analyzers/) · [`AgentGuard.Demo/`](AgentGuard.Demo/) · [`AgentGuard.Verifier/`](AgentGuard.Verifier/) | Projets du notebook 06 : l'analyseur (netstandard2.0, chargé par `OutputItemType="Analyzer"`), le terrain fautif (copie de démo du motif notebook 04 avec `.Result` injecté — 2 avertissements au build), et le vérificateur de verdicts (compilation `CSharpCompilation` + `WithAnalyzers` sur les ref packs du SDK) |
| [`CopilotHarness.App/`](CopilotHarness.App/) | Projet .NET 10 des notebooks 09 et 11 : console à quatre modes (`auth`/`models`/`ask`/`events`) pilotant le harness réel — dépendance unique `GitHub.Copilot.SDK` 1.0.13 — plus le mode `serve` du notebook 11, qui expose les mêmes capacités en HTTP sans changer de binaire |
| [`CopilotHarness.AppHost/`](CopilotHarness.AppHost/) | AppHost du notebook 11 : `apphost.cs` (`#:sdk Aspire.AppHost.Sdk@13.4.6`) + `aspire.config.json`, déclarant le harness comme ressource `Executable` et lui injectant `PORT`, `COPILOT_RESOURCE_NAME` et `COPILOT_MODEL_ID` |
| [`FrontendLab/`](FrontendLab/) | Lab du notebook 10 : AppHost file-based (`apphost.cs` + `aspire.config.json`) déclarant la ressource `frontend`, et `frontend/` (Vite 7 ; `pnpm-workspace.yaml` porte la table `allowBuilds` exigée par pnpm 11+ ; lockfile versionné). **Aucun Docker requis** |
| [`assets/echantillon-test-fr.wav`](assets/echantillon-test-fr.wav) | Échantillon audio FR de test (synthèse SAPI Windows) envoyé au service orchestré |

## Approfondissements (Découverte)

Cette série ne porte aucun palier lettré : la gradation est portée par la numérotation du parcours principal — d'abord l'orchestration, puis l'observabilité et les patterns .NET, enfin les axes qui vinrent de l'Epic. Les prolongements sont dans les liens ci-dessous :

- **la série source** *The Unexpected AI Stack: C#/.NET*, notamment [la Part 4](https://chrlschn.dev/blog/2026/08/the-unexpected-ai-stack-csharp-dotnet-part-4/) dont les trois grains de digestion viennent ici ;
- **le registre des axes** de la série, dans [distilled-axes-registry.md](distilled-axes-registry.md) ;
- **l'axe backend d'observabilité OTLP**, [`aspire-otel/`](../../SemanticKernel/aspire-otel/), qui suit le même pattern SDK file-based ;
- **l'observabilité de la série SemanticKernel**, [`04-Filters-Observability.ipynb`](../../SemanticKernel/SemanticKernel-04-Filters-Observability-Python.ipynb), application directe au service streaming ;
- **la règle de lecture** des README de série, exposée à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Prérequis

- SDK **.NET 10** (`dotnet --version` ≥ 10.0.110) et **CLI Aspire** 13.4.6 (`dotnet tool install -g Aspire.Cli`)
- **Docker** démarré + image locale `whisper-api-whisper-api:latest` (buildée depuis le Dockerfile de `docker-configurations/services/whisper-api`)
- GPU NVIDIA (le conteneur exige `--gpus all` ; la config est dans l'AppHost, `CUDA_VISIBLE_DEVICES=1` = RTX 3090 externe)
- Cache HuggingFace hôte contenant le modèle `faster-whisper-large-v3-turbo` (sinon, premier appel = téléchargement ~1.6 Go, une seule fois)
- Pour le notebook 02 (#10857) : la **pile réelle** joignable — conteneur `comfyui-qwen` démarré (8188) et `VLLM_API_KEY` rendu dans `GenAI/.env` (modèle : [`.env.example`](../../.env.example)) via `scripts/secrets/render_envs.py` depuis `master.env`
- Pour le notebook 04 (#11516) : **aucun Docker requis** — `StreamingAgent.App` compile avec le SDK .NET 10 seul (`dotnet build`), puis le notebook le lance et l'interroge (port local 5128)
- Pour le notebook 05 / `IntegrationTests/` (#11516 Grain 2) : Docker suffit — l'image `postgres:18` est tirée au premier `dotnet test` (~30 s), les conteneurs de test s'auto-purgent
- Pour le notebook 09 / `CopilotHarness.App/` (#10473) : **aucune installation** — le package embarque son runtime ; l'authentification passe par la session `gh` locale (abonnement Copilot requis) ; compter ~2 requêtes premium par passage complet du notebook
- Pour le notebook 11 / `CopilotHarness.AppHost/` (#22388) : **aucun Docker requis**, mais le CLI `aspire` doit voir un SDK .NET 10. Sur un siège où le SDK est en portée utilisateur (`%LOCALAPPDATA%\Microsoft\dotnet`) et où l'hôte `Program Files` ne porte que des runtimes, `aspire run` sort en **code 11** (« requires .NET SDK version 10.0.100 or later. Detected: (not found) ») tant que ce dossier n'est pas dans le `PATH` — `DOTNET_ROOT` seul ne suffit pas. Les modes `auth`/`models`/`ask`/`events` du harness, eux, ne dépendent pas du CLI.
- Pour le notebook 08 : **aucune contrainte d'OS** — l'exemple natif s'adapte (`EnumWindows` sous Windows, `libc!qsort` sous Linux/macOS)
- Pour le notebook 10 / `FrontendLab/` (#22363) : **aucun Docker requis** — Node.js et pnpm (`npm install -g pnpm`) suffisent, la cellule d'installation du carnet lance `pnpm install`. L'AppHost résout `pnpm.cmd` par un **chemin absolu** calculé à l'exécution (`%APPDATA%\npm`), parce que l'orchestrateur n'hérite pas du PATH de l'utilisateur

## Démarrage rapide

```bash
cd MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire/GenAiStack.AppHost
aspire run --detach --isolated      # instance A (ports randomisés)
aspire describe whisper-api         # état + URL du service
aspire logs whisper-api             # journaux unifiés
aspire stop                         # arrêt + suppression des conteneurs
```

Deux instances simultanées : lancer la même commande depuis
`GenAiStack.AppHost-wt2/` (le « deuxième worktree »). Les deux coexistent
sans collision — ports randomisés, noms de conteneurs suffixés.

## Points d'attention

- **Aucun secret dans l'AppHost** : `AUTH_ENABLED=false` désactive l'auth du
  service (contrat `auth_middleware.py`), les variables d'environnement sont
  non-secrètes, le token d'API n'est jamais un littéral.
- **Bind mounts** : le conteneur dépend de `docker-configurations/services/shared`
  (module `lazy_model`) et du cache HuggingFace hôte — chemins résolus
  relativement à l'AppHost pour fonctionner depuis n'importe quel worktree.
- **`--detach` même répertoire** : deux instances `--isolated` du **même**
  répertoire ne coexistent pas (le CLI remplace l'instance précédente) — la
  forme authentique est **deux répertoires** (deux worktrees), démontrée dans
  le notebook §4.
- **`aspire stop` est scopé au worktree** : lancé depuis un autre répertoire, il
  répond « No running AppHost found in the current worktree » alors que
  `aspire ps` liste l'AppHost. Il se lance donc depuis le dossier de l'AppHost —
  et tuer le seul processus enfant laisse l'orchestrateur vivant (c'est lui qui
  possède le cycle de vie de la ressource, cf. notebook 11 §5).

## Voir aussi

- Issue [#10838](https://github.com/jsboige/CoursIA/issues/10838) · Issue [#10857](https://github.com/jsboige/CoursIA/issues/10857) · Epic [#10473](https://github.com/jsboige/CoursIA/issues/10473) · Issue [#22388](https://github.com/jsboige/CoursIA/issues/22388) (harness Copilot SDK orchestré)
- Digestion [#11516](https://github.com/jsboige/CoursIA/issues/11516) (Parts 3-5 : streaming agent, tests d'intégration, observabilité) — série source [chrlschn.dev](https://chrlschn.dev/blog/2026/08/the-unexpected-ai-stack-csharp-dotnet-part-4/)
- Pile GenAI : [`docker-configurations/`](../../../../docker-configurations/)
