# Slides 10 — Audio IA (voix, musique et sons)

Deck de presentation pour la serie **GenAI/Audio** (IA 101 — panorama des 51 carnets).

## Contenu

| Section | Sujet |
|---------|-------|
| I. Le signal | Echantillonnage, spectrogramme, MFCC, STT contre TTS |
| II. Fondations | TTS API (01-1), Whisper API (01-2), Whisper local (01-4), Kokoro ONNX (01-5), choix de moteur |
| III. Voix, musique, effets | Chatterbox (02-01), XTTS (02-02), tags expressifs (02-08), MusicGen (02-03), ACE-Step (02-09), AudioLDM2 (02-10), AudioGen (02-11), MIDI (02-06), YuE2 (02-07), Demucs (02-04), RVC v2 (02-12), passerelle multi-TTS (02-05) |
| IV. Modeles qui ecoutent | Qwen2-Audio (02-13), Qwen3-ASR (02-14), Qwen3-Omni (02-15) |
| V. Orchestration et temps reel | Benchmark STT/TTS (03-1), pipeline STT-LLM-TTS (03-2), Realtime API (03-3), streaming local (03-4), audio en outil MCP (03-5) |
| VI. Applications | Cours narré (04-01), transcription batch (04-02), composition (04-03), synchro A/V (04-04), live coding (04-05) |
| VII. Audiobook | Chaine 04-06 a 04-13 : analyse, casting, prosodie, generation, compilation |
| VIII. Voix et musique mesurees | MOS (04-19), MERT2 (04-15), SheetSage2 (04-16), MIR (04-17), basic-pitch (04-18), separation (04-20), contre-epreuve SI-SDR (04-21), voice leading (04-14) |
| IX. Du scratch au SOTA | Diffusion ecrite a la main (05-1, 05-2), AudioLDM (06-1), HiFi-GAN (06-2), A contre B (06-3) |
| X. Synthese | Parcours, points d'entree, limites et pieges, ce qu'il faut retenir |

Chaque diapositive de contenu porte un renvoi explicite vers son carnet
(`> **Notebook** : ...ipynb`). Les 51 carnets de la serie sont cites au moins une fois.

## Rendu

```bash
# Depuis la racine du repo (dossier slides/)
npx slidev slides/10-audio/slides.md --port 3033
```

## Notebooks associes

`MyIA.AI.Notebooks/GenAI/Audio/` — 51 carnets hors `_archive`, six sous-series
(`01-Foundation`, `02-Advanced`, `03-Orchestration`, `04-Applications`,
`05-Diffusion-from-scratch`, `06-Diffusion-SOTA`). La page de serie
`MyIA.AI.Notebooks/GenAI/Audio/README.md` fait foi sur le contenu et la VRAM de
chaque carnet.

## Notes de production

- **Aucune image matricielle** : le deck est compose de schemas `mermaid`, de
  tableaux comparatifs et de blocs de code. La table de provenance partagee
  (`slides/_tools/image_provenance_declarations.tsv`) n'est donc pas modifiee.
- Les schemas de flux sont en `mermaid` (moteur canonique du depot) ; aucun
  diagramme ASCII.
- La duree indicative du parcours (~30 a 40 h) est une estimation, et non une
  mesure : la duree reelle depend de la machine et du telechargement des modeles.
