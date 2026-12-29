# Fiche d'exécution — Image-03-5 Cache de features LiteCa

Fiche datée de l'exécution du carnet [`Image-03-5-Cache-Features-LiteCa-Python.ipynb`](Image-03-5-Cache-Features-LiteCa-Python.ipynb).
Le carnet porte les concepts durables ; cette fiche porte l'état de la machine et les
résultats de **cette** exécution. Elle se lit avec la sortie du carnet, à laquelle elle
renvoie chiffre par chiffre.

## Date et durée

- Date de l'exécution : 29 décembre 2026.
- Durée totale du carnet : **597 s** (toutes les cellules de code exécutées, 0 erreur).
- Encodeur T5 seul : 181 s sur processeur, avant libération et avant le chargement du
  transformateur.

## Matériel

| Élément | Valeur |
|---|---|
| Carte graphique | NVIDIA GeForce RTX 4060 Laptop GPU — 8,0 Go (8188 MiB) de VRAM |
| Mémoire système | 63,6 Go au total, 13,0 Go libres au lancement |
| Système | Windows 11 (build 10.0.26300) |
| Python | 3.13.16 |

## Versions

| Composant | Version | Licence |
|---|---|---|
| `torch` | 2.14.1+cu126 | BSD-3-Clause |
| `diffusers` | 0.43.0 | Apache-2.0 |
| `transformers` | 5.16.1 | Apache-2.0 |
| `pandas` | 3.0.5 | BSD-3-Clause |
| `bitsandbytes` | 0.50.2 | MIT |
| `LiteCa` | dépôt `samynhn/LiteCa` (métadonnées : 0.0.1) | Apache-2.0 |
| `FLUX.1-schnell` | instantané `169573f54945f633efbe126a40a5676b4228363c` | Apache-2.0 |

## Accès

- **Modèle** : `black-forest-labs/FLUX.1-schnell`, sur le dépôt Hugging Face. L'accès
  suppose l'acceptation des conditions sur la page du modèle ; les poids ne sont pas
  reproduits ici. Le cache local de la machine était déjà peuplé.
- **Bibliothèque** : `LiteCa` installée depuis le dépôt officiel
  (`pip install "git+https://github.com/samynhn/LiteCa.git[diffusers,presets]"`).
- **Aucun jeton d'API n'est nécessaire** : le carnet n'appelle aucun service.
- **Publication primaire** : Shan et al., *LiteCa: Memory-Efficient Feature Caching for
  Diffusion Acceleration*, arXiv 2612.06318. Copie archivée :
  `G:\Mon Drive\MyIA\IA\Bibliographie IA\MachineLearning\Image Generation, Multimodality and Robustness\2026 - Shan et al - LiteCa Memory-Efficient Feature Caching for Diffusion Acceleration (arXiv 2612.06318v1).pdf`.

## Protocole de mesure

- Prompt : `a wooden cabin beside a lake at dusk, warm window light` ; graine `20261229` ;
  résolution 512 × 512 ; 16 pas de débruitage ; `guidance_scale = 0.0`.
- Planning du cache : 3 pas de chauffe, puis un pas calculé sur 3.
- Trois répétitions par configuration, pause de 15 s entre deux mesures ; la répétition la
  plus rapide est retenue, et les trois durées sont conservées dans la table du carnet.

## Résultats

| configuration | pas calculés | temps retenu (s) | cache (Go) | VRAM allouée (Go) | carte (Go) | PSNR (dB) | écart 8 bits |
|---|---|---|---|---|---|---|---|
| référence sans cache | 16/16 | 15,9 | — | 6,72 | 7,62 | — | — |
| résiduel, réutilisation | 7/16 | 7,4 | 0,006 | 6,72 | 7,62 | 29,26 | 4,10 |
| résiduel, Taylor | 7/16 | 7,3 | 0,018 | 6,72 | 7,62 | 26,80 | 6,41 |
| LiteCa rang 1 | 7/16 | 7,9 | 0,035 | 6,72 | 7,66 | 27,30 | 6,06 |
| LiteCa rang 2 | 7/16 | 8,1 | 0,053 | 6,72 | 7,65 | 27,26 | 5,97 |

Les images produites et le tableau de mesures complet sont dans
[`assets/liteca/`](assets/liteca/).

## Ce que cette exécution ne permet pas de conclure

- **Un seul prompt et une seule graine** : le PSNR mesure l'écart entre deux images de la
  même graine, c'est-à-dire la fidélité de l'approximation, pas une qualité d'image. La
  comparaison reste interne au carnet.
- **Seize pas de débruitage** : régime défavorable au cache (un modèle distillé en fait 1 à
  4), et distinct du régime de l'article (FLUX.1-dev, 28 pas et plus).
- **Transformateur NF4 et 512 × 512** : le volume du cache est proportionnel au nombre de
  jetons de la séquence ; à 1024 × 1024, il est quatre fois plus grand.
