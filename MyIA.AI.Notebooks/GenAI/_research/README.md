# GenAI/_research — Pilotes de qualification et validations de terrain

Dossier de travail de la série [GenAI](../README.md) : carnets de qualification
et de validation exécutés avant tout port ou tout passage en cours. Contrairement
aux séries pédagogiques, les carnets ici ne sont pas un parcours ordonné : chacun
répond à une question posée par un chantier en cours, et son statut reflète la
réponse obtenue, pas un niveau de progression.

## Comment lire ce README

- La table ci-dessous présente chaque carnet avec ce qu'il établit et ce qu'il
  ne prétend pas établir.
- Les carnets n'ont pas les mêmes prérequis d'infrastructure : le carnet 01
  compare des tokenizers en C# et par Python.NET, sans GPU ni service ; seul
  le carnet 02 a besoin de la **pile GenAI auto-hébergée** (GPU, services
  vLLM/ComfyUI) et ne tourne donc pas en CI ni sur une machine CPU seule.
- `qwen_sae_inventory.md` est un livrable documentaire (inventaire mesuré),
  pas un carnet : il sert de gate de faisabilité pour l'EPIC #10355.

## Carnets

| # | Notebook | Ce qu'on y apprend | Statut |
|---|---|---|---|
| 01 | [Research-01-RAG04-BPE-Parite-Natif-vs-Qwen-CSharp.ipynb](Research-01-RAG04-BPE-Parite-Natif-vs-Qwen-CSharp.ipynb) | Pilote de qualification Marathon II (#26079) : parité en ids exacts entre le tokenizer natif C# (Microsoft.ML.Tokenizers, `BpeOptions` + pre-tokenizer Qwen réimplanté) et le tokenizer Qwen réel chargé via PythonNet, avant tout port complet de la fournée G2 de la série RAG | livré |
| 02 | [Research-02-e2e-quant-validation-Python.ipynb](Research-02-e2e-quant-validation-Python.ipynb) | Validation de bout en bout des services GenAI quantifiés après migration (Z-Image vLLM bf16, Qwen Image Edit ComfyUI FP8, Wan 2.1 T2V). Mesure du 2026-05-12 : seul le premier test a produit aperçu, latence et VRAM ; les deux autres ont échoué (HTTP 400 puis 401) et n'ont produit ni aperçu ni métrique | livré, résultats partiels |

## Livrable documentaire

| Fichier | Rôle |
|---|---|
| [qwen_sae_inventory.md](qwen_sae_inventory.md) | Inventaire mesuré des tailles de SAE Qwen-Scope candidates pour les phases 3 à 5 de l'EPIC #10355 (gate de faisabilité : trois bases Qwen3.5 inventoriées) |

## Approfondissements

- Le carnet 01 part de [RAG-04-Tokenisation-From-Scratch-CSharp.ipynb](../RAG-et-Memoire-Semantique/RAG-04-Tokenisation-From-Scratch-CSharp.ipynb), qui démontre le BPE from-scratch et charge le tokenizer Qwen réel.
- Les services testés par le carnet 02 sont documentés dans la série [Image](../Image/README.md) et dans [docs/genai/](../../../docs/genai/).
