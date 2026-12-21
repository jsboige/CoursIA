# Synthèse vocale — Deux lectures, un même score, deux dialogues différents

[↑ Applications audio](../../../README.md) · [Comparer des moteurs vocaux](../../../04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb)

« Je ne veux pas, voilà tout. » Le refus tombe au milieu d’un long échange de politesses. Une voix qui se presse et une autre qui laisse durer le silence peuvent en donner deux interprétations convaincantes. Dans le dialogue du banc, deux moteurs obtiennent exactement le même taux d’erreur sur les mots. L’un met neuf secondes de plus que l’autre pour arriver au bout du passage.

Cette expérience propose de choisir les rendus à écouter à partir de mesures de fidélité, de durée et de prosodie. Pour comprendre ce que vaut une égalité, commencez par lire la scène.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour découvrir le banc**, marquez les changements de locuteur dans le dialogue puis comparez les durées.
- **Pour vérifier les scores**, recalculez les taux à partir des distances d’édition enregistrées.
- **Pour préparer une écoute**, choisissez deux rendus et formulez ce que leurs mesures laissent en suspens.

## Parcours principal — Découverte

| Étape | Source | Ce qu'on y apprend |
|---|---|---|
| Installer un rythme | [A, narration](../bench_extracts/extract_A_narration.txt) | Repérer les énumérations et les reprises de souffle dans une description. |
| Changer de ton | [B, dialogue](../bench_extracts/extract_B_dialogue.txt) | Distinguer une question, une réponse et une incise sans indication explicite de voix. |
| Produire et mesurer | [Pilote de synthèse](banc_phase_a0.py) | Rattacher le WAV, la transcription et le contrôle de prosodie à un même essai. |
| Préparer le jugement | [Protocole d’écoute](../../../04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) | Recueillir une appréciation humaine sans dévoiler l’identité du moteur. |

Le taux d’erreur sur les mots (WER) rapporte le nombre minimal de corrections nécessaires pour passer du texte de référence à la transcription au nombre de mots de la référence. Le banc compte 67 mots sur A et 76 sur B. Les résultats ci-dessous proviennent des mesures conservées avec chaque client.

| Relevé | WER sur A | WER sur B | Durée de B | Fréquence du signal |
|---|---:|---:|---:|---:|
| [VoxCPM2](results/voxcpm2/bake_results.json) | 24/67 ≈ 35,82 % | 16/76 ≈ 21,05 % | 22,08 s | 48 kHz |
| [CosyVoice3](results/cosyvoice3/bake_results.json) | 29/67 ≈ 43,28 % | 18/76 ≈ 23,68 % | 21,08 s | 24 kHz |
| [Qwen3-TTS CustomVoice](results/qwen3_tts_customvoice/bake_results.json) | 34/67 ≈ 50,75 % | 18/76 ≈ 23,68 % | 30,40 s | 24 kHz |

Les deux derniers rendus de B ont le même nombre de corrections. Pour savoir si les écarts portent sur les mêmes mots, il faudrait leurs transcriptions intégrales. Pour juger de la place des pauses pendant les 9,32 secondes d’écart, il faudrait aussi les WAV. Les relevés en donnent les caractéristiques, les enregistrements restent hors du dépôt.

## Approfondissements — Pourquoi écouter aussi le meilleur score

Sur B, VoxCPM2 demande le moins de corrections. Le contrôle de voix distingue pourtant deux groupes acoustiques et signale une dérive (`DRIFTING`). Est-ce le moment où la parole change de camp, ou une rupture dans la voix d’un même personnage ? Le rapport global ne situe pas cette transition. Les six mesures portent l’avertissement prosodique `WARN`, y compris celles dont la mélodie est jugée expressive.

Le pilote fait transcrire le français par Whisper `tiny` puis sépare les mots aux espaces en gardant la casse et la ponctuation. Si la référence contient « bon jour » et la transcription « bonjour », il faut une substitution et une suppression pour passer de deux mots à un. Le WER atteint 100 %. Cet exemple donne la mesure de ce que la seule segmentation peut coûter au score.

## Installation — Vérifier les résultats avec Python

Depuis ce dossier, le calcul suivant lit les fichiers publiés avec la bibliothèque standard. Il vérifie le dénominateur sur le texte original et tolère les arrondis à quatre décimales.

```python
from pathlib import Path
import json

for path in sorted(Path("results").glob("*/bake_results.json")):
    for row in json.loads(path.read_text(encoding="utf-8"))["results"]:
        source = next(Path("../bench_extracts").glob(f"extract_{row['extract']}_*.txt"))
        n = len(source.read_text(encoding="utf-8").split())
        assert n == row["n_ref"]
        taux = row["edit_distance"] / n
        assert abs(taux - row["wer"]) < 0.00005
        print(path.parent.name, row["extract"], f"{taux:.2%}", row["gate"])
```

Pour une nouvelle synthèse, consultez la [préparation des environnements](env_setup/SETUP.md) et les [clients disponibles](clients/). Une fois les poids, les dépendances et le son de référence du [client VoxCPM2](clients/voxcpm2.py) disponibles, cet exemple en Bash réserve une destination à la narration.

```bash
python banc_phase_a0.py --client voxcpm2 --language French \
  --text "$(cat ../bench_extracts/extract_A_narration.txt)" --out-root essai/A
```

Le pilote écrit le son et `metrics.json` dans la destination choisie. Vérifiez les éventuelles erreurs de transcription ou de mesure avant de résumer plusieurs essais dans un tableau.

## Pour aller plus loin — Recherche

Reprenez la comparaison sur la même carte graphique. Le banc a utilisé une carte différente pour CosyVoice3 et une voix préréglée pour CustomVoice. Distinguez le temps de calcul de la durée du son produit. Pour une écoute à 48 kHz, préparez aussi les signaux à 24 kHz en conservant leurs originaux. Le rééchantillonnage facilite la présentation des extraits et laisse inchangée l’information disponible à la source.

## Ressources — Tous niveaux

- La [liste des modèles candidats](models_shortlist.md) décrit les modes de synthèse envisagés. Les tableaux de résultats permettent de vérifier ceux qui ont effectivement été mesurés.
- Le [banc à mémoire limitée](../bakeoff_small/README.md) reprend les mêmes textes avec une convention de casse différente. La [lecture longue](../a0c_rerun/README.md) déplace l’attention du score vers les passages manquants.
