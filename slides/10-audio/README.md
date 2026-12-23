# Slides 10 — Audio IA (voix, musique et sons)

Deck de présentation pour la série **GenAI/Audio** (IA 101 — panorama des 51 carnets).

## Contenu

| Section | Sujet |
|---------|-------|
| I. Le signal | Échantillonnage, spectrogramme, MFCC, STT contre TTS |
| II. Fondations | TTS API (01-1), Whisper API (01-2), Whisper local (01-4), Kokoro ONNX (01-5), choix du moteur |
| III. Voix, musique, effets | Chatterbox (02-01), XTTS (02-02), tags expressifs (02-08), MusicGen (02-03), ACE-Step (02-09), AudioLDM2 (02-10), AudioGen (02-11), MIDI (02-06), YuE2 (02-07), Demucs (02-04), RVC v2 (02-12), passerelle multi-TTS (02-05) |
| IV. Modèles qui écoutent | Qwen2-Audio (02-13), Qwen3-ASR (02-14), Qwen3-Omni (02-15) |
| V. Orchestration et temps réel | Benchmark STT/TTS (03-1), pipeline STT-LLM-TTS (03-2), Realtime API (03-3), streaming local (03-4), audio en outil MCP (03-5) |
| VI. Applications | Cours narré (04-01), transcription batch (04-02), composition (04-03), synchro A/V (04-04), live coding (04-05) |
| VII. Audiobook | Chaîne 04-06 à 04-13 : analyse, casting, prosodie, génération, compilation |
| VIII. Voix et musique mesurées | MOS (04-19), MERT2 (04-15), SheetSage2 (04-16), MIR (04-17), basic-pitch (04-18), séparation (04-20), contre-épreuve SI-SDR (04-21), voice leading (04-14) |
| IX. Du scratch au SOTA | Diffusion écrite à la main (05-1, 05-2), AudioLDM (06-1), HiFi-GAN (06-2), A contre B (06-3) |
| X. Synthèse | Parcours, points d'entrée, limites et pièges, ce qu'il faut retenir |

Chaque diapositive de contenu porte un renvoi explicite vers son carnet
(`> **Notebook** : ...ipynb`). Les 51 carnets de la série sont cités au moins une fois.

## Rendu

```bash
# Depuis la racine du repo (dossier slides/)
npx slidev slides/10-audio/slides.md --port 3033
```

## Notebooks associés

`MyIA.AI.Notebooks/GenAI/Audio/` — 51 carnets hors `_archive`, six sous-séries
(`01-Foundation`, `02-Advanced`, `03-Orchestration`, `04-Applications`,
`05-Diffusion-from-scratch`, `06-Diffusion-SOTA`). La page de série
`MyIA.AI.Notebooks/GenAI/Audio/README.md` fait foi sur le contenu et la VRAM de
chaque carnet.

## Notes de production

- **Aucune image matricielle** : le deck est composé de schémas `mermaid`, de
  tableaux comparatifs et de blocs de code. La table de provenance partagée
  (`slides/_tools/image_provenance_declarations.tsv`) n'est donc pas modifiée.
- Les schémas de flux sont en `mermaid` (moteur canonique du dépôt) ; aucun
  diagramme ASCII.
- La durée indicative du parcours (~30 à 40 h) est une estimation, et non une
  mesure : la durée réelle dépend de la machine et du téléchargement des modèles.
- Les séparateurs de section s'écrivent `---` puis `layout: section` **sur la
  ligne suivante**, sans ligne vide : une ligne vide entre les deux fait créer
  à Slidev une diapositive qui n'affiche que le texte « layout: section ».
