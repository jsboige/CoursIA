# Synthèse vocale sur 8 Go — Quand la mélodie manque de recul

[↑ Applications audio](../../../README.md) · [Comparer des moteurs vocaux](../../../04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb)

La voix monte, descend et parcourt plus d’une octave. Peut-on en conclure que la lecture est expressive ? Sur le premier extrait de Chatterbox, le contour de la voix reçoit le verdict `EXPRESSIVE`. L’analyse par syllabe répond `INSUFFICIENT`. Pour comprendre pourquoi, il faut passer de l’étendue des notes à la façon dont elles se succèdent.

Ce banc étudie la synthèse de parole avec une contrainte de mémoire. Le pilote charge un moteur à la fois, le fait lire, puis libère la mémoire avant de passer au suivant. Les relevés permettent de travailler sur les mesures sans installer les modèles.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comparer les lectures**, lisez les extraits A et B et cherchez le moment où le ton devrait changer.
- **Pour comprendre les verdicts**, rapprochez le mouvement de hauteur du nombre de syllabes détectées.
- **Pour refaire les calculs**, partez des distances d’édition avant de décider s’il faut produire un nouveau son.

## Parcours principal — Découverte

| Étape | Source | Ce qu'on y apprend |
|---|---|---|
| Suivre le récit | [A, narration](../bench_extracts/extract_A_narration.txt) | Anticiper les pauses dans une description qui accumule les signes de fatigue. |
| Suivre les répliques | [B, dialogue](../bench_extracts/extract_B_dialogue.txt) | Écouter comment une réponse très brève interrompt une longue demande. |
| Mesurer le mouvement | [Relevé Chatterbox](results/chatterbox_mtl_v3/bake_results.json) | Comparer les variations de hauteur sur toute la lecture et entre syllabes voisines. |
| Repérer les données absentes | [Pocket sur A](results/pocket_tts/A__pocket_tts.json) et [sur B](results/pocket_tts/B__pocket_tts.json) | Distinguer une mesure acoustique disponible d’une transcription manquante. |

| Rendu | Syllabes détectées | Contour global | Analyse syllabique | Taux d’erreur sur les mots |
|---|---:|---|---|---:|
| Chatterbox, A | 51 | `EXPRESSIVE` | `INSUFFICIENT` | 28/67 ≈ 41,79 % |
| Chatterbox, B | 63 | `EXPRESSIVE` | `EXPRESSIVE` | 19/76 = 25 % |
| Pocket, A | 10 | `EXPRESSIVE` | `INSUFFICIENT` | Non mesuré |
| Pocket, B | 24 | `EXPRESSIVE` | `INSUFFICIENT` | Non mesuré |

## Approfondissements — Le temps nécessaire pour reconnaître un motif

Sur A, Chatterbox varie en moyenne de 6,05 demi-tons entre deux syllabes, contre 2,94 sur B. Pourquoi l’analyse est-elle plus affirmative sur B ? L’[analyseur syllabique](../syllable_pitch.py) attend au moins 60 syllabes pour étudier la concentration des notes et la répétition des motifs. Avec 51 syllabes, il sait mesurer un saut de hauteur. Il lui manque du recul pour dire si la voix reproduit inlassablement le même dessin mélodique.

Pour Pocket, distinguez aussi le temps de calcul (`render_s`) de la durée sonore (`metrics.duration_s`). Sur A, la machine a travaillé 21,7 secondes pour un signal de 3,76 secondes. Les essais sur processeur ont été réalisés sans charger le transcripteur. La valeur `wer: null` laisse donc ouverte une question essentielle. Jusqu’à quel mot le moteur est-il allé ?

### Où la transcription s’écarte du texte

Le taux d’erreur sur les mots (WER) rapporte la distance d’édition à la longueur du texte de référence. Le [pilote](bake.py) met les mots en minuscules et les sépare sur les espaces. La ponctuation reste attachée aux mots quand le texte la présente ainsi. La [mesure sur la narration longue](../a0c_rerun/README.md) utilise une autre normalisation.

Dans `hyp_first200`, cherchez le premier désaccord avec l’extrait A. Une fin de génération prématurée a aussi été signalée pour Chatterbox. La transcription partielle ne permet pas de trancher entre une erreur de reconnaissance, une prononciation imprécise et un passage absent. Il faut réaligner le son sur le texte pour départager ces hypothèses. Les WAV sont extérieurs au dossier.

## Installation — Explorer les résultats sans charger de modèle

Depuis ce dossier, Python permet de refaire le calcul de fidélité de Chatterbox.

```python
from pathlib import Path
import json

path = Path("results/chatterbox_mtl_v3/bake_results.json")
for row in json.loads(path.read_text(encoding="utf-8"))["results"]:
    taux = row["edit_distance"] / row["n_ref"]
    print(row["extract"], f"{taux:.2%}", row["g_verdict"], row["s_verdict"])
```

Pour afficher les clients et les textes disponibles, lancez `python bake.py --list`. Les [adaptateurs](clients.py) pour Kyutai TTS 1.6B et Fun-CosyVoice restent à compléter. Leurs noms dans la liste indiquent des essais possibles, sans résultats comparables ici.

Pour préparer une nouvelle mesure, vérifiez l’organisation des entrées. Le relevé Chatterbox regroupe des mesures antérieures consolidées à la main. Le [script Chatterbox](measure_chatterbox_mtl_v3.py) propose de les reproduire à partir des fichiers de [bench_extracts](../bench_extracts/). Son exécution de bout en bout reste à vérifier. Le [script Pocket](measure_pocket_tts.py) attend `extract_A/text.txt` et `extract_B/text.txt` sous le chemin passé à `--extract-dir`. Copiez les mêmes textes dans cette arborescence de travail et réservez une sortie distincte aux nouveaux sons. Lancez les modules depuis le dossier parent `prosody_lab` pour que les instruments communs soient accessibles.

## Pour aller plus loin — Recherche

Rassemblez plusieurs lectures de longueur croissante et notez à partir de quel passage l’analyse de structure devient possible. Comparez alors des lectures intégrales de longueur voisine. Si l’un des moteurs s’arrête au milieu d’une phrase, gardez cette interruption comme résultat de fidélité avant de comparer les mélodies.

## Ressources — Tous niveaux

- Les [mesures globales](../prosody_metrics.py) décrivent la distribution des hauteurs sur le signal.
- Le [banc des autres moteurs](../bakeoff_large/README.md) reprend A et B, avec des fréquences d’échantillonnage et des conditions matérielles à prendre en compte.
- Le [carnet d’évaluation subjective](../../../04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) propose un protocole pour confronter la mesure à l’écoute.
