<!-- FICHIER GENERE par scripts/notebook_tools/dependances/dependency_manifest.py : ne pas editer a la main -->

# Manifeste des dependances du cursus

Fichier genere par `scripts/notebook_tools/dependances/dependency_manifest.py` (#27544) sur `c3e1905bef06ddeaa0efd582ad00f1717f66f571`, sans reseau. Politique : `scripts/notebook_tools/dependency_manifest_policy.json`. Ne pas editer a la main : la sortie est regeneree a chaque execution de l'organe.

Les PRs de renommage reprennent le manifeste et ses projections depuis `main` ; seule une PR qui modifie les dependances regenere ce groupe de fichiers. La regeneration planifiee met le manifeste a jour et n'actualise l'empreinte du verrou que si la projection des dependances est inchangee, sans re-resoudre ses versions.

Mesure : 3340 carnets, fichiers de dependances du cursus et hors cursus, 13 series, 311 groupes de repertoires, 80 groupes inclus dans l'image CPU, 56 conflits de versions.

**Origine des motifs** : `mesure` = deduit d'une lecture du depot ; `declaration` = regle ecrite dans la politique versionnee, contestable.

## 1. Table par serie et sous-serie

| Groupe | Serie | Sous-serie | Noyaux | Fichiers de dependances | Carnets | GPU | Cle d'API (nb) | Service reseau | Verdict | Service optionnel | Motifs (origine) | Lacunes de declaration |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `MyIA.AI.Notebooks` |  | - | .NET | aucun | 1 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/CaseStudies` | CaseStudies | - | .NET, Python, Rust | MyIA.AI.Notebooks/CaseStudies/requirements.txt | 3 | non | - | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward | - |
| `MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/solution` | CaseStudies | Audit-Algorithme | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Audit-Algorithme/student` | CaseStudies | Audit-Algorithme | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical/solution` | CaseStudies | Diagnostic-Medical | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Diagnostic-Medical/student` | CaseStudies | Diagnostic-Medical | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Planification-Oncologie/solution` | CaseStudies | Planification-Oncologie | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Planification-Oncologie/student` | CaseStudies | Planification-Oncologie | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Reseau-Electrique-Intelligent/solution` | CaseStudies | Reseau-Electrique-Intelligent | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/CaseStudies/Reseau-Electrique-Intelligent/student` | CaseStudies | Reseau-Electrique-Intelligent | .NET, Python, Rust | aucun | 3 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/GameTheory` | GameTheory | - | Python, .NET, Rust, autre | MyIA.AI.Notebooks/GameTheory/requirements.txt | 204 | non | 1 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | torch |
| `MyIA.AI.Notebooks/GameTheory/Coalitions` | GameTheory | Coalitions | Python, Rust, .NET, autre | aucun | 15 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/GameTheory/Dynamics` | GameTheory | Dynamics | .NET, Python, Rust, autre | aucun | 34 | non | 2 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GameTheory/Metajeux` | GameTheory | Metajeux | .NET, Python, Rust | aucun | 19 | non | - | - | **inclus** | non | - | torch |
| `MyIA.AI.Notebooks/GameTheory/MultiAgentRL` | GameTheory | MultiAgentRL | .NET, Python, Rust, autre | aucun | 13 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/GameTheory/SocialChoice` | GameTheory | SocialChoice | .NET, Python, Rust, autre | aucun | 46 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/GameTheory/gateway` | GameTheory | gateway | - | MyIA.AI.Notebooks/GameTheory/gateway/requirements.txt | 0 | non | - | - | **inclus** | non | declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/GenAI` | GenAI | - | Python, .NET, autre, Rust | MyIA.AI.Notebooks/GenAI/requirements-audio-audiocraft.txt, MyIA.AI.Notebooks/GenAI/requirements-audio.txt, MyIA.AI.Notebooks/GenAI/requirements-video.txt, MyIA.AI.Notebooks/GenAI/requirements.txt | 0 | non | - | - | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : fichier de dependances optionnel : MyIA.AI.Notebooks/GenAI/requirements-audio-audiocraft.txt, MyIA.AI.Notebooks/GenAI/requirements-audio.txt, MyIA.AI.Notebooks/GenAI/requirements-video.txt | - |
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment` | GenAI | 00-GenAI-Environment | Python, .NET | aucun | 11 | oui | 5 | ComfyUI, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 11 | pyyaml |
| `MyIA.AI.Notebooks/GenAI/3D` | GenAI | 3D | Python, autre | aucun | 14 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 6 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/AgentFramework` | GenAI | AgentFramework | autre, .NET, Python | aucun | 3 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Audio/01-Foundation` | GenAI | Audio | Python | aucun | 5 | oui | 2 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/02-Advanced` | GenAI | Audio | Python, autre | aucun | 15 | oui | 4 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 14 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 7 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/03-Orchestration` | GenAI | Audio | Python, autre | aucun | 5 | oui | 2 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/04-Applications` | GenAI | Audio | Python | aucun | 6 | oui | 4 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Audiobook` | GenAI | Audio | Python | aucun | 7 | non | 5 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 17 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Musique` | GenAI | Audio | autre, Python | aucun | 7 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 5 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Audio/04-Applications/04-Voix` | GenAI | Audio | Python | aucun | 3 | non | 2 | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/05-Diffusion-from-scratch` | GenAI | Audio | Python | aucun | 2 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Audio/06-Diffusion-SOTA` | GenAI | Audio | Python, Rust | aucun | 4 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/GenAI/Audio/_archive` | GenAI | Audio | Python | aucun | 1 | oui | - | orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS API, orchestrateur GenAI / Whisper API ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/CaseStudies/Barbie-Schreck` | GenAI | CaseStudies | Python | aucun | 2 | non | 1 | ComfyUI | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI | - |
| `MyIA.AI.Notebooks/GenAI/CaseStudies/Fort-Boyard` | GenAI | CaseStudies | Python | aucun | 2 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/CaseStudies/Medical-Chatbot` | GenAI | CaseStudies | Python | aucun | 2 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/CaseStudies/Recipe-Maker` | GenAI | CaseStudies | Python | aucun | 2 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/FallacyDetection` | GenAI | FallacyDetection | .NET, Python | aucun | 7 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/FineTuning` | GenAI | FineTuning | .NET, Python | aucun | 22 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 19 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | peft |
| `MyIA.AI.Notebooks/GenAI/HumorDetection` | GenAI | HumorDetection | .NET, Python, Rust | aucun | 3 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Image/01-Foundation` | GenAI | Image | Python | aucun | 9 | non | 5 | ComfyUI | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 27 | - |
| `MyIA.AI.Notebooks/GenAI/Image/02-Advanced` | GenAI | Image | Python | aucun | 5 | oui | 6 | ComfyUI | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 10 | - |
| `MyIA.AI.Notebooks/GenAI/Image/03-Orchestration` | GenAI | Image | Python | aucun | 5 | oui | 3 | ComfyUI | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/GenAI/Image/04-Applications` | GenAI | Image | Python | aucun | 7 | non | 7 | ComfyUI | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 10 | - |
| `MyIA.AI.Notebooks/GenAI/Image/05-History` | GenAI | Image | Python, .NET, Rust | aucun | 14 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Image/examples` | GenAI | Image | Python | aucun | 3 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 10 | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet` | GenAI | Integrations-DotNet | .NET | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Aspire` | GenAI | Integrations-DotNet | .NET | aucun | 11 | non | - | ComfyUI, Forge (SD.Next) | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI, Forge (SD.Next) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CSharpRepl` | GenAI | Integrations-DotNet | .NET | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/CopilotSDK` | GenAI | Integrations-DotNet | .NET | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Orleans` | GenAI | Integrations-DotNet | .NET | aucun | 4 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Integrations-DotNet/Scrutor` | GenAI | Integrations-DotNet | .NET | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-1-Chatbots` | GenAI | Plateformes-Conversationnelles | Python | aucun | 7 | non | 4 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 16 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-2-Forms` | GenAI | Plateformes-Conversationnelles | Python, .NET, Rust | aucun | 4 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-3-RAG-et-Embeddings` | GenAI | Plateformes-Conversationnelles | Python | aucun | 2 | non | 5 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-4-MCP-Server` | GenAI | Plateformes-Conversationnelles | Python | aucun | 4 | non | 5 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 8 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/03-Functional/03-5-Multi-Provider` | GenAI | Plateformes-Conversationnelles | Python | aucun | 3 | non | 3 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/05-Playwright-AI-Engine` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | 2 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/AI-Engine-WordPress/06-Securite-et-Methode` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 5 | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/01-decouverte` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/02-navigation-authentification` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/03-chat-streaming` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/04-rag-tools-avances` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/05-multi-tenant-ci` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Plateformes-Conversationnelles/Open-WebUI/Playwright-OWUI/06-nouveautes-v0.10` | GenAI | Plateformes-Conversationnelles | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/PostTraining` | GenAI | PostTraining | Python, .NET | MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt | 30 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 13 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique` | GenAI | RAG-et-Memoire-Semantique | Python, .NET | aucun | 18 | oui | 2 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 34 | - |
| `MyIA.AI.Notebooks/GenAI/RAG-et-Memoire-Semantique/_archive` | GenAI | RAG-et-Memoire-Semantique | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Capability` | GenAI | Security | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 3 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Control` | GenAI | Security | Python | aucun | 1 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Security/Oversight` | GenAI | Security | Python, .NET | aucun | 8 | non | 2 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/GenAI/Security/RedTeam` | GenAI | Security | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Security/Tooling` | GenAI | Security | Python | aucun | 2 | non | 2 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/SemanticKernel` | GenAI | SemanticKernel | Python, Rust, .NET | aucun | 31 | non | 3 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 9 | - |
| `MyIA.AI.Notebooks/GenAI/Texte` | GenAI | Texte | Python, .NET, Rust | MyIA.AI.Notebooks/GenAI/Texte/requirements-structured-outputs.txt | 53 | oui | 8 | TTS (FishAudio), orchestrateur GenAI / TTS | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 10 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : TTS (FishAudio), orchestrateur GenAI / TTS ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 39 | peft, trl |
| `MyIA.AI.Notebooks/GenAI/Texte/TransformerVariants` | GenAI | Texte | .NET, Python | aucun | 12 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/01-decouverte/demo-2-references-contexte/ressources/projet-exemple` | GenAI | Vibe-Coding | - | MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/01-decouverte/demo-2-references-contexte/ressources/projet-exemple/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/notebooks` | GenAI | Vibe-Coding | Python | aucun | 5 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claudish/notebooks` | GenAI | Vibe-Coding | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Vibe-Coding/analyzers` | GenAI | Vibe-Coding | .NET | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/GenAI/Video/01-Foundation` | GenAI | Video | Python | aucun | 6 | oui | 1 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/Video/02-Advanced` | GenAI | Video | Python, Rust | aucun | 9 | oui | 3 | ComfyUI | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 6 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/GenAI/Video/03-Orchestration` | GenAI | Video | Python | aucun | 3 | oui | 4 | ComfyUI | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/GenAI/Video/04-Applications` | GenAI | Video | Python | aucun | 6 | oui | 2 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) | - |
| `MyIA.AI.Notebooks/GenAI/_research` | GenAI | _research | .NET, Python | aucun | 2 | oui | 4 | ComfyUI | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), bitsandbytes, torchaudio, torchvision) ; declaration : service conteneurise requis (patron Planners) : ComfyUI ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 9 | - |
| `MyIA.AI.Notebooks/IIT` | IIT | - | .NET, Python, Rust, autre | MyIA.AI.Notebooks/IIT/requirements.txt | 16 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series` | IIT | ICT-Series | .NET, Python, Rust, autre | MyIA.AI.Notebooks/IIT/ICT-Series/requirements-torchlens.txt | 125 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : version Python canonique ambigue pour le noyau coursia-ml-training (3.11 (po-2028) ou 3.12 (po-2023) : la lecture diverge entre sieges, aucun conflit n'est declare) : aucun conflit declare ; mesure : conflit de versions d'interpreteur : MyIA.AI.Notebooks/IIT/ICT-Series/pyproject.toml [tool.coursia.pinned_env.requires-python] exige Python >=3.9,<3.10, le noyau canonique python3 est Python 3.13 ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 3 | datasets, peft, torch, transformers, trl |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-08-ValenceFieldsAndAnimats` | IIT | ICT-Series | Python, .NET, Rust | aucun | 9 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/ICT-11-Capstone-PhiFK` | IIT | ICT-Series | .NET, Python, Rust | aucun | 32 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles` | IIT | ICT-Series | .NET, Python, Rust, autre | aucun | 50 | oui | 1 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 4 carnet(s) de la serie ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | torch, transformers |
| `MyIA.AI.Notebooks/ML/AgentsDonnees` | ML | AgentsDonnees | Python | MyIA.AI.Notebooks/ML/AgentsDonnees/requirements.txt | 0 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day1-Foundations/Labs` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day2-Document-Agents/Labs/Lab2-RFP-Analysis` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day2-Document-Agents/Labs/Lab3-CV-Screening` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day3-Data-Agents/Labs/Lab4-DataWrangling` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day3-Data-Agents/Labs/Lab5-Viz-ML` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day3-Data-Agents/Labs/Lab6-First-Agent` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/AgentsDonnees/Day3-Data-Agents/Labs/Lab7-Data-Analysis-Agent` | ML | AgentsDonnees | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement` | ML | ApprentissageParRenforcement | .NET, Python, Rust | MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt | 63 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/PostTraining` | ML | ApprentissageParRenforcement | .NET, Python | aucun | 12 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway` | ML | ApprentissageParRenforcement | - | MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/gateway/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond` | ML | ApprentissageProfond | .NET, Python, Rust | aucun | 43 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 15 carnet(s) de la serie | diffusers, scikit-learn, torch, torchvision |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/_archive` | ML | ApprentissageProfond | Python | aucun | 3 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie | torch, torchvision |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique` | ML | ApprentissageSymbolique | .NET, Python, Rust, autre | MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt | 37 | oui | 1 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 4 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | tensorflow, torchvision |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/_archive/2026-07-04-Neurosymbolic-EML-precurseur-SL12` | ML | ApprentissageSymbolique | Python | aucun | 2 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique/vendor/difflogic/experiments` | ML | ApprentissageSymbolique | - | MyIA.AI.Notebooks/ML/ApprentissageSymbolique/vendor/difflogic/experiments/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours` | ML | DataScienceWithAgents | Python, .NET, Rust, autre | MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/requirements.txt | 70 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) | transformers |
| `MyIA.AI.Notebooks/ML/ML.Net` | ML | ML.Net | .NET, Python, Rust | MyIA.AI.Notebooks/ML/ML.Net/requirements.txt | 32 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents` | ML | OrchestrationAgents | Python | MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt | 0 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day4-Foundations` | ML | OrchestrationAgents | Python | aucun | 2 | non | - | orchestrateur GenAI / TTS | **service optionnel** | oui | declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day5-DS-Star` | ML | OrchestrationAgents | Python | aucun | 7 | non | - | orchestrateur GenAI / TTS | **service optionnel** | oui | declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day6-MLE-Star` | ML | OrchestrationAgents | Python | aucun | 3 | non | - | orchestrateur GenAI / TTS | **service optionnel** | oui | declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/ML/OrchestrationAgents/Day7-Production` | ML | OrchestrationAgents | Python | aucun | 2 | non | 1 | orchestrateur GenAI / TTS | **service optionnel** | oui | declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS | - |
| `MyIA.AI.Notebooks/ML/PythonDonnees` | ML | PythonDonnees | .NET, Python, Rust | aucun | 14 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/ML/Vision` | ML | Vision | .NET, Python, Rust, autre | MyIA.AI.Notebooks/ML/Vision/requirements.txt | 16 | oui | 2 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 12 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) | python-dotenv |
| `MyIA.AI.Notebooks/ML/Vision/Scattering` | ML | Vision | Python | aucun | 4 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) | scikit-learn |
| `MyIA.AI.Notebooks/NLP` | NLP | - | Python, .NET, Rust | MyIA.AI.Notebooks/NLP/requirements.txt | 26 | non | - | - | **inclus** | non | - | torch |
| `MyIA.AI.Notebooks/NLP/gateway` | NLP | gateway | - | MyIA.AI.Notebooks/NLP/gateway/requirements.txt | 0 | non | - | - | **inclus** | non | declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/Probas` | Probas | - | Python | MyIA.AI.Notebooks/Probas/requirements.txt | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Applications` | Probas | Applications | Python, .NET, Rust | aucun | 8 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Applications/Marches` | Probas | Applications | .NET, Python, Rust | aucun | 4 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Applications/Percolation` | Probas | Applications | .NET, Python, Rust, autre | aucun | 14 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Causalite` | Probas | Causalite | .NET, Python, Rust | aucun | 19 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory` | Probas | DecisionTheory | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/Actuariat` | Probas | DecisionTheory | .NET, Python, Rust | aucun | 11 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/DecInfer` | Probas | DecisionTheory | .NET, autre | aucun | 11 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; mesure : noyau non-Python (.NET, autre) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/Probas/DecisionTheory/DecPyMC` | Probas | DecisionTheory | Python, .NET, autre, Rust | aucun | 15 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Fondations` | Probas | Fondations | .NET, Python, Rust | aucun | 7 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Infer` | Probas | Infer | .NET, Python | aucun | 23 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/Probas/Infer/gateway` | Probas | Infer | - | MyIA.AI.Notebooks/Probas/Infer/gateway/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/Probas/Infer/scripts` | Probas | Infer | - | MyIA.AI.Notebooks/Probas/Infer/scripts/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/Probas/PyMC` | Probas | PyMC | Python, .NET | aucun | 23 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/QuantConnect` | QuantConnect | - | .NET, Python, Rust, autre | MyIA.AI.Notebooks/QuantConnect/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/CSharp` | QuantConnect | CSharp | .NET | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/QuantConnect/ML-Training-Pipeline` | QuantConnect | ML-Training-Pipeline | Python, .NET | aucun | 19 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/Python` | QuantConnect | Python | Python, .NET, Rust | aucun | 89 | oui | 2 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 11 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/Python/research` | QuantConnect | Python | Python | aucun | 2 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/kelly_lean` | QuantConnect | kelly_lean | .NET, autre, Python, Rust | aucun | 16 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples/Crypto-MultiCanal` | QuantConnect | partner-course-quant-trading | Python | aucun | 4 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/examples/Sector-Momentum` | QuantConnect | partner-course-quant-trading | Python | aucun | 4 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/kit-transitoire/01-ML-RandomForest` | QuantConnect | partner-course-quant-trading | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/kit-transitoire/02-ML-XGBoost` | QuantConnect | partner-course-quant-trading | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/partner-course-quant-trading/kit-transitoire/03-Framework-Composite` | QuantConnect | partner-course-quant-trading | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/AdaptiveAssetAllocation` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/AllWeather` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Alpha-Correlation-Analysis` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/BTC-ML` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/CSharp-BTC-EMA-Cross` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/CSharp-BTC-MACD-ADX` | QuantConnect | projects | Python, .NET | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/CSharp-CTG-Momentum` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Chronos-Foundation-Forecasting` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Congress-Trades-Copy` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Corrective-AI` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Crypto-LSTM-Prediction` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/Crypto-MultiCanal` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM` | QuantConnect | projects | Python | aucun | 1 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/DualMomentum` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/DualMomentumNoTLT` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/DynamicVIXSpyRegime-QC` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Alpha` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Crypto` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Index` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/EMA-Cross-Stocks` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ETF-Pairs` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Ensemble-DLinear-TFT` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/FamaFrench` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Filing-Language-Stability` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ForexCarry` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_EMATrend` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_FamaFrenchAllWeather` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_MomentumRegime` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Framework_Composite_TrendWeather` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/FuturesTrend` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Gaussian-Direction-Classifier` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/GraphSAGE-MultiAsset-Ranking` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/HAR-RV-Kelly` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/InverseVolatility-Rank` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/LSTM-Forecasting` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/LongShortHarvest-QC` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-Classification` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-DeepLearning` | QuantConnect | projects | Python | aucun | 1 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-EnhancedPairs` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-Ensemble` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-FeatureEngineering` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-FinBERT-Sentiment` | QuantConnect | projects | Python | aucun | 1 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-HeadShoulders-CNN` | QuantConnect | projects | Python | aucun | 1 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-RandomForest` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-Regression` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-Reversion-Trending` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-SVM` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-TextClassification` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-XGBoost` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Mamba-Crypto-Ranking` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/MeanReversion` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/MomentumStrategy` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Multi-Layer-EMA` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Option-Wheel` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Options-VGT` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/OptionsIncome` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/OvernightAnomaly-QC` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/PairsTrading` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Portfolio-IBKR-Coinbase-Hybrid` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Portfolio-IBKR-Coinbase-Hybrid/paper_harness` | QuantConnect | projects | - | MyIA.AI.Notebooks/QuantConnect/projects/Portfolio-IBKR-Coinbase-Hybrid/paper_harness/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) ; declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Portfolio-Optimization-ML` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/RL-Options-Hedging` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/RL-Portfolio` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/RegimeSwitching` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Reinforcement-Learning-Trading` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Research-Executor` | QuantConnect | projects | Python | aucun | 10 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/RiskParity` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Sector-ML-Classification` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/SectorMomentum` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Sparse-Index-Tracking-QC` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Stoploss-Volatility-ML` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/TFT-Crypto-Ranking` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/Temporal-CNN-Prediction` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Trend-Following` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/TrendFilteredMeanReversion` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/TrendStocks-Alpha` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/TrendStocksLite` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/TurnOfMonth` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/VIX-TermStructure` | QuantConnect | projects | Python | aucun | 2 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Vol-Ensemble-Conservative` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/Vol-GARCH-Target` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/projects/_docs` | QuantConnect | projects | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | - |
| `MyIA.AI.Notebooks/QuantConnect/research` | QuantConnect | research | Python, Rust | aucun | 28 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 3 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (TensorFlow) | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Dynamiques` | SciencesCalcul | Biologie | .NET, Python, Rust | aucun | 11 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Evolution` | SciencesCalcul | Biologie | Python, .NET, Rust | aucun | 6 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones` | SciencesCalcul | Biologie | Python, Rust, .NET | aucun | 9 | non | - | - | **inclus** | non | - | scikit-learn, torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Sequences` | SciencesCalcul | Biologie | Python, .NET | aucun | 4 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Structures` | SciencesCalcul | Biologie | Python, Rust, .NET | aucun | 7 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Droit` | SciencesCalcul | Droit | .NET, Python, Rust | aucun | 14 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Geographie` | SciencesCalcul | Geographie | Python | MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt | 6 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 12 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique` | SciencesCalcul | Informatique | .NET, Python, Rust, autre | MyIA.AI.Notebooks/SciencesCalcul/Informatique/requirements.txt | 0 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Automata` | SciencesCalcul | Informatique | .NET, Python, Rust, autre | aucun | 34 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity` | SciencesCalcul | Informatique | .NET, Python, Rust | aucun | 133 | non | - | - | **inclus** | non | - | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression` | SciencesCalcul | Informatique | .NET, Python, Rust, autre | aucun | 50 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 13 | torch, transformers |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression/Compression_lean` | SciencesCalcul | Informatique | autre | aucun | 2 | non | - | - | **exclu** | non | mesure : noyau non-Python (autre) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Cryptography` | SciencesCalcul | Informatique | .NET | aucun | 7 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/InformationTheory` | SciencesCalcul | Informatique | .NET, Python, Rust, autre | aucun | 24 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/SignalProcessing` | SciencesCalcul | Informatique | .NET, Python, Rust | aucun | 25 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification` | SciencesCalcul | Informatique | autre, Python, .NET, Rust | aucun | 15 | non | 1 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 8 | python-dotenv, z3-solver |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques` | SciencesCalcul | Mathematiques | Python, .NET | aucun | 3 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/AlgebreLineaire` | SciencesCalcul | Mathematiques | autre | aucun | 3 | non | - | - | **exclu** | non | mesure : noyau non-Python (autre) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Analyse` | SciencesCalcul | Mathematiques | Python, .NET, Rust, autre | aucun | 60 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois` | SciencesCalcul | Mathematiques | Python, autre | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/requirements.txt | 5 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/GeometrieDifferentielle` | SciencesCalcul | Mathematiques | Python | aucun | 3 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry` | SciencesCalcul | Mathematiques | Python, .NET | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Geometry/requirements.txt | 17 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck` | SciencesCalcul | Mathematiques | autre, Python, .NET, Rust | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Grothendieck/requirements.txt | 30 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands` | SciencesCalcul | Mathematiques | autre, Python, Rust, .NET | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Langlands/requirements.txt | 20 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds` | SciencesCalcul | Mathematiques | .NET, Python, Rust | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python-requirements-legacy.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-02-Invariants-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-04-Geometrie-Hyperbolique-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-05-Dynamique-Tresses-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-06-Empilements-Cercles-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-08-Trichotomie-Diffeomorphismes-Surfaces-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-09-Geometries-Thurston-Orbifoldes-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-10-Monoide-Somme-Connexe-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-11-Entrelacs-Legendre-Python-requirements.txt, MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/requirements.txt | 17 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Nombres` | SciencesCalcul | Mathematiques | Python, Rust | aucun | 4 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200` | SciencesCalcul | Mathematiques | Python, Rust, .NET | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Riemann200/requirements.txt | 35 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100` | SciencesCalcul | Mathematiques | .NET, Python, Rust, autre | MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Serre100/requirements.txt | 90 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Chaines` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 49 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Constructeur` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 14 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Echelles` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 25 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/InformationQuantique` | SciencesCalcul | Physique | .NET, Python, Rust, autre | aucun | 22 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Integrales` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 13 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 16 | non | - | - | **inclus** | non | - | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Numerique` | SciencesCalcul | Physique | .NET, Python, Rust | aucun | 7 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML` | SciencesCalcul | Physique | Python, autre | aucun | 22 | oui | - | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 6 carnet(s) de la serie | torch |
| `MyIA.AI.Notebooks/Search` | Search | - | .NET, Python, Rust, autre | MyIA.AI.Notebooks/Search/requirements.txt | 0 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations` | Search | Part1-Foundations | .NET, Python, Rust, autre | MyIA.AI.Notebooks/Search/Part1-Foundations/requirements-automata.txt | 75 | oui | 1 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 2 carnet(s) de la serie | - |
| `MyIA.AI.Notebooks/Search/Part1-Foundations/InformedSearch` | Search | Part1-Foundations | .NET, Python, Rust | aucun | 14 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Search/Part2-CSP` | Search | Part2-CSP | .NET, Python, Rust | aucun | 30 | non | 1 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/Search/Part3-Cas-pratiques` | Search | Part3-Cas-pratiques | .NET, Python, Rust | aucun | 71 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Search/Part4-Metaheuristics` | Search | Part4-Metaheuristics | .NET, Python, Rust | MyIA.AI.Notebooks/Search/Part4-Metaheuristics/requirements-mgs-tsp.txt | 29 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Search/Part4-Metaheuristics/MGS-vs-mealpy` | Search | Part4-Metaheuristics | .NET, Rust | aucun | 17 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET, Rust) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/Search/Part5-Frontieres` | Search | Part5-Frontieres | .NET, Python, Rust | aucun | 30 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Search/_archive` | Search | _archive | Python | aucun | 2 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/Sudoku` | Sudoku | - | .NET, Rust, Python, autre | MyIA.AI.Notebooks/Sudoku/requirements.txt | 70 | oui | 1 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (JAX, PyTorch (roues CUDA)) | python-dotenv |
| `MyIA.AI.Notebooks/SymbolicAI` | SymbolicAI | - | .NET | aucun | 1 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis` | SymbolicAI | ArgumentAnalysis | .NET, autre, Rust, Python | MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt | 60 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-06-JTMS` | SymbolicAI | ArgumentAnalysis | .NET, autre, Rust, Python | aucun | 13 | non | 1 | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 5 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/Argumentation-08-ExecutionRestitutionSurete` | SymbolicAI | ArgumentAnalysis | autre, Python, Rust | aucun | 9 | non | 2 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 6 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/_archive` | SymbolicAI | ArgumentAnalysis | Python | aucun | 4 | non | 1 | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/groupe-I2-contre-arguments-aspic` | SymbolicAI | ArgumentAnalysis | Python | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA), torchvision) | - |
| `MyIA.AI.Notebooks/SymbolicAI/Clips` | SymbolicAI | Clips | autre | aucun | 2 | non | - | - | **exclu** | non | mesure : noyau non-Python (autre) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SymbolicAI/Lean` | SymbolicAI | Lean | Python, autre, .NET, Rust | MyIA.AI.Notebooks/SymbolicAI/Lean/requirements.txt | 61 | oui | 4 | orchestrateur GenAI / TTS | **exclu** | oui | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : service conteneurise requis (patron Planners) : orchestrateur GenAI / TTS ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 3 | torch |
| `MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests` | SymbolicAI | Lean | - | MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/requirements.txt | 0 | non | - | - | **inclus** | non | declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners` | SymbolicAI | Planners | Python, .NET, Rust, autre | MyIA.AI.Notebooks/SymbolicAI/Planners/requirements.txt | 0 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/00-Environment` | SymbolicAI | Planners | Python | aucun | 1 | non | - | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/01-Foundation` | SymbolicAI | Planners | .NET, Python, Rust | aucun | 9 | non | - | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/02-Classical` | SymbolicAI | Planners | .NET, Python, autre, Rust | aucun | 10 | non | - | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/03-Advanced` | SymbolicAI | Planners | .NET, Python | aucun | 8 | non | - | planners-fast-downward | **exclu** | oui | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; declaration : service conteneurise requis (patron Planners) : planners-fast-downward ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 3 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/04-NeuroSymbolic` | SymbolicAI | Planners | Python, .NET | aucun | 5 | oui | 4 | - | **exclu** | non | mesure : GPU requis : marqueur mesure dans 1 carnet(s) de la serie ; declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) | python-dotenv |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/_archive` | SymbolicAI | Planners | .NET | aucun | 1 | non | - | - | **exclu** | non | declaration : taille : distribution(s) lourde(s) hors image CPU legere (PyTorch (roues CUDA)) ; mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb` | SymbolicAI | SemanticWeb | .NET, Python, Rust | MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/requirements.txt | 55 | non | 2 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/RDF.Net-Legacy` | SymbolicAI | SemanticWeb | .NET | aucun | 1 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts` | SymbolicAI | SmartContracts | Python, .NET, Rust, autre | MyIA.AI.Notebooks/SymbolicAI/SmartContracts/requirements-optional.txt, MyIA.AI.Notebooks/SymbolicAI/SmartContracts/requirements.txt | 0 | non | - | - | **service optionnel** | oui | declaration : fichier de dependances optionnel : MyIA.AI.Notebooks/SymbolicAI/SmartContracts/requirements-optional.txt | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/00-Foundations` | SymbolicAI | SmartContracts | Python | aucun | 5 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/01-Solidity-Foundation` | SymbolicAI | SmartContracts | .NET, Python | aucun | 6 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/02-Solidity-Advanced` | SymbolicAI | SmartContracts | Python, Rust, autre, .NET | aucun | 11 | non | 1 | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/03-Foundry-Testing` | SymbolicAI | SmartContracts | Python | aucun | 3 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/04-Privacy-Cryptography` | SymbolicAI | SmartContracts | Python | aucun | 3 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/05-Alternative-Chains` | SymbolicAI | SmartContracts | Python, autre, .NET, Rust | aucun | 9 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SmartContracts/06-Real-World` | SymbolicAI | SmartContracts | .NET, Python, Rust | aucun | 7 | non | 1 | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Resharp` | SymbolicAI | SolveursSMT | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3` | SymbolicAI | SolveursSMT | .NET, Python, Rust | MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/requirements.txt | 65 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3-Linq2Z3` | SymbolicAI | SolveursSMT | .NET | aucun | 19 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python ; mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 2 | - |
| `MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/gateway` | SymbolicAI | SolveursSMT | - | MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/gateway/requirements.txt | 0 | non | - | - | **inclus** | non | declaration : aucun carnet dans ce groupe ni dans ses sous-repertoires : famille de noyau non mesurable ; l'absence de mesure n'exclut pas le groupe | - |
| `MyIA.AI.Notebooks/SymbolicAI/SymPy` | SymbolicAI | SymPy | .NET, Python | aucun | 9 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/SymbolicAI/Tweety` | SymbolicAI | Tweety | Python, .NET, autre, Rust | MyIA.AI.Notebooks/SymbolicAI/Tweety/requirements.txt | 40 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 1 | - |
| `MyIA.AI.Notebooks/SymbolicAI/Tweety/_probes` | SymbolicAI | Tweety | .NET | aucun | 1 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |
| `MyIA.AI.Notebooks/SymbolicAI/_archive` | SymbolicAI | _archive | Python | aucun | 1 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 3 | - |
| `MyIA.AI.Notebooks/cross-series/AgentSystems` | cross-series | AgentSystems | .NET, Python, Rust | aucun | 10 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | - |
| `MyIA.AI.Notebooks/cross-series/Evaluation-Livraison` | cross-series | Evaluation-Livraison | Python | aucun | 1 | non | - | - | **inclus** | non | mesure : appel(s) de service dont l'URL n'est pas lisible sur la ligne de l'appel : 4 | pyyaml |
| `MyIA.AI.Notebooks/cross-series/NotionsInteractives` | cross-series | NotionsInteractives | Python | aucun | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/cross-series/matching-cv` | cross-series | matching-cv | Python | MyIA.AI.Notebooks/cross-series/matching-cv/requirements.txt | 1 | non | - | - | **inclus** | non | - | - |
| `MyIA.AI.Notebooks/cross-series/socle-metadata-driven` | cross-series | socle-metadata-driven | .NET | aucun | 2 | non | - | - | **exclu** | non | mesure : noyau non-Python (.NET) : hors image CPU Python | - |

## 2. Conflits de versions

| Paquet | Classe | Specifications en presence | Sources | Resolution proposee |
|---|---|---|---|---|
| `accelerate` | specifier_divergent | >=0.25.0, >=0.30.0, >=1.0.0 | >=0.25.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.30.0 (MyIA.AI.Notebooks/GenAI/requirements-video.txt); >=1.0.0 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.0.0 |
| `anthropic` | specifier_divergent | >=0.18.0, >=0.20.0, >=0.21.0, >=0.25.0 | >=0.18.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=0.20.0 (MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/requirements.txt); >=0.21.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.25.0 (MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.25.0 |
| `audiocraft` | specifier_divergent | ==1.3.0, >=1.3.0 | ==1.3.0 (MyIA.AI.Notebooks/GenAI/requirements-audio-audiocraft.txt); >=1.3.0 (MyIA.AI.Notebooks/GenAI/requirements-audio.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.3.0 |
| `automata-lib` | specifier_divergent | >=7.1.0, >=9.2.0 | >=7.1.0 (MyIA.AI.Notebooks/Search/Part1-Foundations/requirements-automata.txt); >=9.2.0 (MyIA.AI.Notebooks/Search/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=9.2.0 |
| `bitsandbytes` | specifier_divergent | >=0.41.0, >=0.43.0, >=0.44.0 | >=0.41.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.43.0 (MyIA.AI.Notebooks/GenAI/requirements-video.txt); >=0.44.0 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.44.0 |
| `black` | specifier_divergent | >=23.0.0, >=24.0.0 | >=23.0.0 (MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/01-decouverte/demo-2-references-contexte/ressources/projet-exemple/requirements.txt); >=24.0.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=24.0.0 |
| `botorch` | specifier_divergent | ==0.18.1, >=0.18 | ==0.18.1 (MyIA.AI.Notebooks/Probas/requirements.txt); >=0.18 (MyIA.AI.Notebooks/Probas/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.18 |
| `cvxpy` | specifier_divergent | >=1.4.0, >=1.5 | >=1.4.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=1.5 (MyIA.AI.Notebooks/Search/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.5 |
| `datasets` | specifier_divergent | >=2.14.0, >=3.0.0, >=5.0 | >=2.14.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=3.0.0 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt); >=5.0 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=5.0 |
| `demucs` | specifier_divergent | >=4.0.0, >=4.0.1 | >=4.0.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=4.0.1 (MyIA.AI.Notebooks/GenAI/requirements-audio.txt) | retenir l'intersection des bornes (la plus stricte) -> >=4.0.1 |
| `diffusers` | specifier_divergent | >=0.24.0, >=0.30.0 | >=0.24.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.30.0 (MyIA.AI.Notebooks/GenAI/requirements-video.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.30.0 |
| `faster-whisper` | specifier_divergent | >=0.10.0, >=1.0.0 | >=0.10.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=1.0.0 (MyIA.AI.Notebooks/GenAI/requirements-audio.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.0.0 |
| `flake8` | specifier_divergent | >=6.0.0, >=7.0.0 | >=6.0.0 (MyIA.AI.Notebooks/GenAI/Vibe-Coding/Claude-Code/01-decouverte/demo-2-references-contexte/ressources/projet-exemple/requirements.txt); >=7.0.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=7.0.0 |
| `gpytorch` | specifier_divergent | ==1.15.2, >=1.15 | ==1.15.2 (MyIA.AI.Notebooks/Probas/requirements.txt); >=1.15 (MyIA.AI.Notebooks/Probas/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.15 |
| `httpx` | specifier_divergent | >=0.27, >=0.27,<1 | >=0.27 (MyIA.AI.Notebooks/SciencesCalcul/Informatique/requirements.txt); >=0.27,<1 (MyIA.AI.Notebooks/GenAI/Texte/requirements-structured-outputs.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.27,<1 |
| `ipykernel` | specifier_divergent | ==7.4.0, >=6.0, >=6.29.0 | ==7.4.0 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=6.0 (MyIA.AI.Notebooks/ML/ML.Net/requirements.txt); >=6.29.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=6.29.0 |
| `ipywidgets` | specifier_divergent | ==8.1.9, >=8.0.0, >=8.1 | ==8.1.9 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=8.0.0 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=8.1 (MyIA.AI.Notebooks/Search/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=8.1 |
| `jpype1` | specifier_divergent | ==1.8.1, >=1.4 | ==1.8.1 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=1.4 (MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Galois/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.4 |
| `jupyter-kernel-gateway` | specifier_divergent | >=3.0, >=3.0,<4 | >=3.0 (MyIA.AI.Notebooks/GameTheory/gateway/requirements.txt); >=3.0,<4 (MyIA.AI.Notebooks/Search/Part4-Metaheuristics/requirements-mgs-tsp.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.0,<4 |
| `langchain` | specifier_divergent | >=0.1.0, >=0.3.0 | >=0.1.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=0.3.0 (MyIA.AI.Notebooks/ML/AgentsDonnees/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.3.0 |
| `langchain-openai` | specifier_divergent | >=0.0.5, >=0.2.0 | >=0.0.5 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=0.2.0 (MyIA.AI.Notebooks/ML/AgentsDonnees/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.2.0 |
| `matplotlib` | specifier_divergent | ==3.10.9, >=3.5, >=3.7, >=3.7,<3.11, >=3.8 | ==3.10.9 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=3.5 (MyIA.AI.Notebooks/SymbolicAI/SmartContracts/requirements.txt); >=3.7 (MyIA.AI.Notebooks/CaseStudies/requirements.txt); >=3.7,<3.11 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt); >=3.8 (MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.8,<3.11 |
| `moviepy` | specifier_divergent | >=1.0, >=2.0,<3 | >=1.0 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt); >=2.0,<3 (MyIA.AI.Notebooks/GenAI/requirements-video.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.0,<3 |
| `nest-asyncio` | specifier_divergent | ==1.6.0, >=1.6.0 | ==1.6.0 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=1.6.0 (MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.6.0 |
| `networkx` | specifier_divergent | ==3.7, >=3.0, >=3.1, >=3.3 | ==3.7 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=3.0 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=3.1 (MyIA.AI.Notebooks/Search/requirements.txt); >=3.3 (MyIA.AI.Notebooks/SymbolicAI/Planners/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.3 |
| `numpy` | specifier_divergent | >=1.21,<2.0, >=1.24, >=1.24,<2.5 | >=1.21,<2.0 (MyIA.AI.Notebooks/IIT/requirements.txt); >=1.24 (MyIA.AI.Notebooks/CaseStudies/requirements.txt); >=1.24,<2.5 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.24,<2.0 |
| `open-spiel` | specifier_divergent | >=1.4, >=2.0 | >=1.4 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=2.0 (MyIA.AI.Notebooks/GameTheory/gateway/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.0 |
| `openai` | specifier_divergent | ==2.54.0, >=1.0, >=1.12.0, >=1.55,<3, >=2.0.0 | ==2.54.0 (MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt); >=1.0 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt); >=1.12.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=1.55,<3 (MyIA.AI.Notebooks/GenAI/Texte/requirements-structured-outputs.txt); >=2.0.0 (MyIA.AI.Notebooks/SymbolicAI/Lean/agent_tests/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.0.0,<3 |
| `optuna` | specifier_divergent | >=3.0, >=3.5.0 | >=3.0 (MyIA.AI.Notebooks/Search/requirements.txt); >=3.5.0 (MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.5.0 |
| `ortools` | specifier_divergent | >=9.11, >=9.8 | >=9.11 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=9.8 (MyIA.AI.Notebooks/CaseStudies/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=9.11 |
| `pandas` | specifier_divergent | ==3.0.6, >=2.0 | ==3.0.6 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=2.0 (MyIA.AI.Notebooks/CaseStudies/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.0 |
| `pyarrow` | specifier_divergent | >=14.0.0, >=25, >=26.0.0 | >=14.0.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=25 (MyIA.AI.Notebooks/SciencesCalcul/Geographie/requirements.txt); >=26.0.0 (MyIA.AI.Notebooks/GameTheory/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=26.0.0 |
| `pydantic` | specifier_divergent | ==2.12.5, >=2.6.0, >=2.7,<3 | ==2.12.5 (MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt); >=2.6.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=2.7,<3 (MyIA.AI.Notebooks/GenAI/Texte/requirements-structured-outputs.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.7,<3 |
| `pydantic-settings` | specifier_divergent | >=2.0.0, >=2.1.0 | >=2.0.0 (MyIA.AI.Notebooks/ML/OrchestrationAgents/requirements.txt); >=2.1.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.1.0 |
| `pydub` | specifier_divergent | >=0.25.0, >=0.25.1 | >=0.25.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.25.1 (MyIA.AI.Notebooks/GenAI/requirements-audio.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.25.1 |
| `pytest` | specifier_divergent | ==9.2.0, >=7.0.0, >=8.0.0 | ==9.2.0 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=7.0.0 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=8.0.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=8.0.0 |
| `python-dotenv` | specifier_divergent | ==1.2.4, >=1.0 | ==1.2.4 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=1.0 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.0 |
| `python-sat` | specifier_divergent | ==1.9.dev25, >=0.1, >=0.1.8, >=1.8.dev13 | ==1.9.dev25 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=0.1 (MyIA.AI.Notebooks/SymbolicAI/Tweety/requirements.txt); >=0.1.8 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=1.8.dev13 (MyIA.AI.Notebooks/Search/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.8.dev13 |
| `qwen-vl-utils` | specifier_divergent | >=0.0.1, >=0.0.8 | >=0.0.1 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=0.0.8 (MyIA.AI.Notebooks/GenAI/requirements-video.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.0.8 |
| `rdflib` | specifier_divergent | ==7.6.0, >=7.0, >=7.0.0,<8.0.0 | ==7.6.0 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=7.0 (MyIA.AI.Notebooks/CaseStudies/requirements.txt); >=7.0.0,<8.0.0 (MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=7.0,<8.0.0 |
| `requests` | specifier_divergent | ==2.34.2, >=2.28, >=2.31 | ==2.34.2 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=2.28 (MyIA.AI.Notebooks/SymbolicAI/SmartContracts/requirements.txt); >=2.31 (MyIA.AI.Notebooks/GameTheory/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.31 |
| `scikit-learn` | pin_exact_divergent | ==1.5.2, ==1.9.1, >=1.2, >=1.3, >=1.4 | ==1.5.2 (MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/requirements.txt); ==1.9.1 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=1.2 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=1.3 (MyIA.AI.Notebooks/Search/requirements.txt); >=1.4 (MyIA.AI.Notebooks/CaseStudies/requirements.txt) | retenir le pin le plus haut, puis aligner les series en aval -> paquet ecarte |
| `scipy` | specifier_divergent | ==1.14.1, >=0.13.3, >=1.10, >=1.11,<1.19, >=1.11.0, >=1.13 | ==1.14.1 (MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours/requirements.txt); >=0.13.3 (MyIA.AI.Notebooks/IIT/requirements.txt); >=1.10 (MyIA.AI.Notebooks/CaseStudies/requirements.txt); >=1.11,<1.19 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt); >=1.11.0 (MyIA.AI.Notebooks/GenAI/requirements-audio.txt); >=1.13 (MyIA.AI.Notebooks/ML/ML.Net/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.13,<1.19 |
| `semantic-kernel` | specifier_divergent | ==1.47.0, >=1.0.0, >=1.39 | ==1.47.0 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=1.0.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=1.39 (MyIA.AI.Notebooks/SciencesCalcul/Informatique/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.39 |
| `spacy` | specifier_divergent | >=3.7.0,<4, >=3.8 | >=3.7.0,<4 (MyIA.AI.Notebooks/NLP/requirements.txt); >=3.8 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.8,<4 |
| `stable-baselines3` | specifier_divergent | >=2.0, >=2.2.0 | >=2.0 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt); >=2.2.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=2.2.0 |
| `sympy` | specifier_divergent | >=1.12, >=1.14 | >=1.12 (MyIA.AI.Notebooks/GameTheory/requirements.txt); >=1.14 (MyIA.AI.Notebooks/SciencesCalcul/Mathematiques/Noeuds/KNOTS-07-Feuilletages-Godbillon-Vey-Python-requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.14 |
| `tokenizers` | specifier_divergent | <1, >=0.21 | <1 (MyIA.AI.Notebooks/cross-series/matching-cv/requirements.txt); >=0.21 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=0.21,<1 |
| `torch` | incompatible | ==2.14.0, >=2.0, >=2.0,<2.12, >=2.0,<2.16, >=2.1.0, >=2.13 | ==2.14.0 (MyIA.AI.Notebooks/ML/Vision/requirements.txt); >=2.0 (MyIA.AI.Notebooks/Sudoku/requirements.txt); >=2.0,<2.12 (MyIA.AI.Notebooks/ML/ApprentissageSymbolique/requirements.txt); >=2.0,<2.16 (MyIA.AI.Notebooks/CaseStudies/requirements.txt); >=2.1.0 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt); >=2.13 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt) | aucune version commune : le paquet est ecarte du manifeste consolide -> paquet ecarte |
| `torchvision` | pin_exact_divergent | ==0.29.0, ==0.29.1, >=0.15.0 | ==0.29.0 (MyIA.AI.Notebooks/ML/Vision/requirements.txt); ==0.29.1 (MyIA.AI.Notebooks/SymbolicAI/ArgumentAnalysis/requirements.txt); >=0.15.0 (MyIA.AI.Notebooks/GenAI/requirements.txt) | retenir le pin le plus haut, puis aligner les series en aval -> paquet ecarte |
| `tqdm` | specifier_divergent | >=4.65, >=4.66.0 | >=4.65 (MyIA.AI.Notebooks/SymbolicAI/SemanticWeb/requirements.txt); >=4.66.0 (MyIA.AI.Notebooks/GenAI/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=4.66.0 |
| `transformers` | specifier_divergent | >=4.35.0, >=4.37.0, >=4.40.0, >=5.12, >=5.15.0 | >=4.35.0 (MyIA.AI.Notebooks/GenAI/requirements.txt); >=4.37.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=4.40.0 (MyIA.AI.Notebooks/GenAI/requirements-video.txt); >=5.12 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt); >=5.15.0 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=5.15.0 |
| `trl` | specifier_divergent | >=1.10, >=1.9.2 | >=1.10 (MyIA.AI.Notebooks/ML/ApprentissageParRenforcement/requirements.txt); >=1.9.2 (MyIA.AI.Notebooks/GenAI/PostTraining/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.10 |
| `xgboost` | specifier_divergent | >=2.0.0, >=3.0 | >=2.0.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt); >=3.0 (MyIA.AI.Notebooks/ML/ML.Net/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=3.0 |
| `yfinance` | specifier_divergent | >=0.2, >=1.8.0 | >=0.2 (MyIA.AI.Notebooks/Probas/requirements.txt); >=1.8.0 (MyIA.AI.Notebooks/QuantConnect/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=1.8.0 |
| `z3-solver` | specifier_divergent | >=4.12, >=4.13 | >=4.12 (MyIA.AI.Notebooks/SymbolicAI/SolveursSMT/Z3/requirements.txt); >=4.13 (MyIA.AI.Notebooks/CaseStudies/requirements.txt) | retenir l'intersection des bornes (la plus stricte) -> >=4.13 |

## 3. Manifeste consolide (source unique des paquets de l'image)

| Paquet | Version retenue | Groupes | Conflit |
|---|---|---|---|
| `agent-framework-core` | 1.26.0 | 1 | non |
| `agent-framework-openai` | 1.18.2 | 1 | non |
| `anthropic` | a resoudre | 9 | oui |
| `antropy` | a resoudre | 3 | non |
| `automata-lib` | a resoudre | 7 | oui |
| `axelrod` | 4.14.0 | 7 | non |
| `brotli` | a resoudre | 6 | non |
| `chromadb` | a resoudre | 1 | non |
| `cryptography` | a resoudre | 3 | non |
| `cvxpy` | a resoudre | 7 | oui |
| `deap` | a resoudre | 7 | non |
| `dowhy` | a resoudre | 7 | non |
| `duckduckgo-search` | a resoudre | 1 | non |
| `esda` | a resoudre | 1 | non |
| `eth-account` | a resoudre | 7 | non |
| `eth-tester` | a resoudre | 7 | non |
| `eth-utils` | a resoudre | 7 | non |
| `flask` | a resoudre | 1 | non |
| `flipper` | a resoudre | 8 | non |
| `folium` | a resoudre | 1 | non |
| `fooof` | a resoudre | 3 | non |
| `geopandas` | a resoudre | 1 | non |
| `google-adk` | 2.17.1 | 1 | non |
| `google-cloud-bigquery` | a resoudre | 1 | non |
| `google-generativeai` | a resoudre | 1 | non |
| `graphviz` | a resoudre | 14 | non |
| `gymnasium` | a resoudre | 7 | non |
| `hmmlearn` | a resoudre | 2 | non |
| `httpx` | a resoudre | 6 | oui |
| `ipykernel` | a resoudre | 18 | oui |
| `ipywidgets` | a resoudre | 14 | oui |
| `joblib` | a resoudre | 3 | non |
| `jpype1` | a resoudre | 9 | oui |
| `jupyter` | a resoudre | 9 | non |
| `jupyter-kernel-gateway` | a resoudre | 4 | oui |
| `jupyterlab` | a resoudre | 1 | non |
| `kaggle` | a resoudre | 1 | non |
| `kglab` | a resoudre | 1 | non |
| `langchain` | a resoudre | 9 | oui |
| `langchain-community` | a resoudre | 8 | non |
| `langchain-core` | a resoudre | 8 | non |
| `langchain-experimental` | a resoudre | 9 | non |
| `langchain-openai` | a resoudre | 9 | oui |
| `langgraph` | a resoudre | 8 | non |
| `lean-interact` | a resoudre | 8 | non |
| `libpysal` | a resoudre | 1 | non |
| `litellm` | 1.109.0 | 1 | non |
| `lxml` | a resoudre | 6 | non |
| `lz4` | a resoudre | 6 | non |
| `mapclassify` | a resoudre | 1 | non |
| `matching` | a resoudre | 1 | non |
| `matplotlib` | a resoudre | 55 | oui |
| `mealpy` | a resoudre | 7 | non |
| `mlflow` | a resoudre | 1 | non |
| `mpmath` | a resoudre | 8 | non |
| `mpyc` | a resoudre | 7 | non |
| `nashpy` | a resoudre | 7 | non |
| `nest-asyncio` | a resoudre | 9 | oui |
| `networkx` | a resoudre | 24 | oui |
| `nltk` | a resoudre | 2 | non |
| `numpy` | a resoudre | 52 | oui |
| `onnx` | a resoudre | 1 | non |
| `onnxruntime` | a resoudre | 1 | non |
| `open-spiel` | a resoudre | 7 | oui |
| `openai` | 2.54.0 | 23 | oui |
| `opentelemetry-sdk` | a resoudre | 1 | non |
| `optuna` | a resoudre | 8 | oui |
| `ortools` | a resoudre | 15 | oui |
| `owlready2` | a resoudre | 1 | non |
| `owlrl` | a resoudre | 4 | non |
| `pandas` | a resoudre | 53 | oui |
| `papermill` | a resoudre | 7 | non |
| `pettingzoo` | a resoudre | 7 | non |
| `phe` | a resoudre | 7 | non |
| `pillow` | a resoudre | 6 | non |
| `playwright` | a resoudre | 1 | non |
| `pulp` | a resoudre | 20 | non |
| `py-ecc` | a resoudre | 7 | non |
| `py-evm` | a resoudre | 7 | non |
| `py-solc-x` | a resoudre | 7 | non |
| `pyarrow` | a resoudre | 8 | oui |
| `pycryptodome` | a resoudre | 7 | non |
| `pydantic` | 2.12.5 | 1 | oui |
| `pydantic-settings` | a resoudre | 1 | oui |
| `pyemd` | 0.5.1 | 3 | non |
| `pygad` | a resoudre | 7 | non |
| `pymoo` | a resoudre | 7 | non |
| `pyphi` | 1.2.0 | 3 | non |
| `pyproj` | a resoudre | 1 | non |
| `pyshacl` | a resoudre | 1 | non |
| `pysui` | a resoudre | 7 | non |
| `pytest` | a resoudre | 11 | oui |
| `pytest-asyncio` | a resoudre | 2 | non |
| `pytest-html` | a resoudre | 1 | non |
| `pytest-playwright` | a resoudre | 1 | non |
| `python-bitcoinlib` | a resoudre | 7 | non |
| `python-constraint` | a resoudre | 7 | non |
| `python-dotenv` | a resoudre | 25 | oui |
| `python-sat` | a resoudre | 15 | oui |
| `pyvis` | a resoudre | 1 | non |
| `rasterio` | a resoudre | 1 | non |
| `rdflib` | a resoudre | 4 | oui |
| `realalg` | a resoudre | 1 | non |
| `reasonable` | a resoudre | 1 | non |
| `requests` | a resoudre | 17 | oui |
| `rustuna` | 0.3.1 | 7 | non |
| `scikit-learn` | a resoudre | 32 | oui |
| `scipy` | a resoudre | 33 | oui |
| `seaborn` | a resoudre | 16 | non |
| `semantic-kernel` | a resoudre | 15 | oui |
| `seqeval` | a resoudre | 2 | non |
| `setreplace` | a resoudre | 8 | non |
| `shap` | a resoudre | 1 | non |
| `shapely` | a resoudre | 1 | non |
| `skl2onnx` | a resoudre | 1 | non |
| `sklearn-crfsuite` | a resoudre | 2 | non |
| `snappy` | a resoudre | 8 | non |
| `spacy` | a resoudre | 2 | oui |
| `sparqlwrapper` | a resoudre | 1 | non |
| `statsmodels` | a resoudre | 2 | non |
| `stim` | a resoudre | 6 | non |
| `stumpy` | a resoudre | 1 | non |
| `sympy` | a resoudre | 15 | oui |
| `tabulate` | a resoudre | 7 | non |
| `tavily-python` | a resoudre | 1 | non |
| `tenseal` | a resoudre | 7 | non |
| `tokenizers` | a resoudre | 1 | oui |
| `torchlens` | 3.0.3 | 2 | non |
| `tqdm` | a resoudre | 9 | oui |
| `vyper` | a resoudre | 7 | non |
| `web3` | a resoudre | 7 | non |
| `werkzeug` | a resoudre | 1 | non |
| `xgboost` | a resoudre | 2 | oui |
| `xrpl-py` | a resoudre | 7 | non |
| `z3-solver` | a resoudre | 17 | oui |
| `zstandard` | a resoudre | 6 | non |

## 4. Lacunes de declaration

Paquets **importes** par les carnets d'un groupe mais **absents** de ses fichiers de dependances : l'image ne les installera pas, le carnet echouera a l'execution. La correspondance import -> paquet est une declaration (voir la politique) ; l'absence dans les fichiers de dependances est une mesure.

| Groupe | Paquets importes non declares |
|---|---|
| `MyIA.AI.Notebooks/GameTheory` | torch |
| `MyIA.AI.Notebooks/GameTheory/Metajeux` | torch |
| `MyIA.AI.Notebooks/GenAI/00-GenAI-Environment` | pyyaml |
| `MyIA.AI.Notebooks/GenAI/FineTuning` | peft |
| `MyIA.AI.Notebooks/GenAI/Texte` | peft, trl |
| `MyIA.AI.Notebooks/IIT/ICT-Series` | datasets, peft, torch, transformers, trl |
| `MyIA.AI.Notebooks/IIT/ICT-Series/lentilles` | torch, transformers |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond` | diffusers, scikit-learn, torch, torchvision |
| `MyIA.AI.Notebooks/ML/ApprentissageProfond/_archive` | torch, torchvision |
| `MyIA.AI.Notebooks/ML/ApprentissageSymbolique` | tensorflow, torchvision |
| `MyIA.AI.Notebooks/ML/DataScienceWithAgents/02-ML-Cours` | transformers |
| `MyIA.AI.Notebooks/ML/Vision` | python-dotenv |
| `MyIA.AI.Notebooks/ML/Vision/Scattering` | scikit-learn |
| `MyIA.AI.Notebooks/NLP` | torch |
| `MyIA.AI.Notebooks/QuantConnect/Python` | torch |
| `MyIA.AI.Notebooks/QuantConnect/Python/research` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/Crypto-LSTM-Prediction` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/DL-LSTM` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/Ensemble-DLinear-TFT` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/GraphSAGE-MultiAsset-Ranking` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/ML-FinBERT-Sentiment` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/Mamba-Crypto-Ranking` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/RL-Options-Hedging` | torch |
| `MyIA.AI.Notebooks/QuantConnect/projects/TFT-Crypto-Ranking` | torch |
| `MyIA.AI.Notebooks/QuantConnect/research` | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Biologie/Neurones` | scikit-learn, torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Complexity` | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Compression` | torch, transformers |
| `MyIA.AI.Notebooks/SciencesCalcul/Informatique/Verification` | python-dotenv, z3-solver |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/Jauge` | torch |
| `MyIA.AI.Notebooks/SciencesCalcul/Physique/PhysiqueML` | torch |
| `MyIA.AI.Notebooks/Sudoku` | python-dotenv |
| `MyIA.AI.Notebooks/SymbolicAI/Lean` | torch |
| `MyIA.AI.Notebooks/SymbolicAI/Planners/04-NeuroSymbolic` | python-dotenv |
| `MyIA.AI.Notebooks/cross-series/Evaluation-Livraison` | pyyaml |

## 5. Divergences canonique/observe (organe #23073)

Aucune bibliotheque a plusieurs versions dans le corpus.

## 6. Fichiers de dependances hors cursus

Ces fichiers servent l'outillage et les services, pas les series : ils n'entrent pas dans le manifeste de l'image.

- `docker-configurations/notebook-runner/requirements-learning.lock.txt`
- `docker-configurations/notebook-runner/requirements-learning.txt`
- `docker-configurations/services/comfyui-qwen/workspace/requirements.txt`
- `docker-configurations/services/orchestrator/requirements.txt`
- `scripts/coordination/requirements.txt`
- `scripts/genai-stack/requirements.txt`
- `scripts/notebook_tools/requirements.txt`
- `scripts/notebook_tools/rust_conformance.d/sudoku-00-environment.yaml`
- `scripts/sudoku/requirements.txt`
