# ZONOS3-Mini — Une voix peut-elle lire fidèlement et lasser l’oreille ?

[↑ Applications audio](../../../README.md) · [Comparer des voix](../../../04-Voix/Audio-04-07-TTS-Voice-Benchmark-Python.ipynb)

Le meilleur des trois transcripteurs sur cet extrait retrouve le texte avec un taux d’erreur de 6,37 %. Le contrôle de prosodie rejette pourtant la lecture. Pour comprendre cet écart, essayez de lire une page entière en revenant sans cesse aux mêmes notes. Chaque mot peut rester reconnaissable alors que la mélodie cesse d’aider à suivre la phrase.

L’extrait C est un passage de narration longue. Le moteur utilise ici la voix française fournie avec les poids, une graine fixée à 42 et le moteur d’exécution natif ggml sous CUDA. Les relevés permettent de séparer ce qui tient au texte, au rythme et au calcul.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour suivre la lecture**, partez des pauses et cherchez ce qui allonge la durée.
- **Pour interpréter le verdict**, rapprochez les transcriptions des mesures mélodiques.
- **Pour reproduire le contrôle**, reconstruisez l’entrée du banc avec les seuls relevés publiés.

## Parcours principal — Découverte

| Étape | Relevé | Ce qu'on y apprend |
|---|---|---|
| Vérifier le texte | [Découpage, rendu et transcriptions](zonos3-mini-a0c-metrics.json) | Recomposer le passage avant de chercher les mots absents de l’audio. |
| Situer les pauses | [Comparaison des silences](silence-comparaison.json) | Rapporter le silence détecté à la durée de chaque lecture. |
| Suivre la mélodie | [Verdict prosodique](prosody-verdict.json) | Distinguer une voix stable d’une intonation variée. |
| Lire le résultat synthétique | [Entrée du banc](bank_entry.json) | Identifier les informations que le format commun conserve et celles qu’il faut retrouver dans le rapport complet. |

### Près d’une minute de plus pour le même texte

Le [pilote](zonos3_measure.py) regroupe les phrases jusqu’à 280 caractères. Une phrase trop longue est découpée aux limites des propositions et forme son propre groupe. Le contrôle `chunk_identity` retrouve les 1 649 caractères du texte normalisé en réinsérant sept espaces entre les huit morceaux. Cette vérification porte sur le texte envoyé au moteur. La fidélité de la parole produite se mesure ensuite.

| Mesure | ZONOS3-Mini | Zonos v0.1 |
|---|---:|---:|
| Durée du rendu | 146,75 s | 88,384 s |
| Durée cumulée sous le seuil de silence | 36,29 s | 13,12 s |
| Part de silence | 24,73 % | 14,84 % |
| Intervalles de silence détectés | 60 | 23 |

Le [détecteur](zonos3_silence.py) retient les intervalles d’au moins 0,3 seconde sous −45 dBFS. Divisez 36,29 par 146,75, puis 13,12 par 88,384. En calculant la différence avant tout arrondi, on obtient **9,88 points**. Le silence détecté représente 23,17 des 58,37 secondes supplémentaires. Il reste environ 35 secondes à examiner dans le signal que le détecteur n’a pas classé comme silence. Le champ `voiced_s` désigne ce complément.

## Approfondissements — Ce que les instruments entendent

Le taux d’erreur sur les mots (WER) passe de 29,96 % avec `tiny` à 17,60 % avec `small` et 6,37 % avec `large-v3` sur le même enregistrement. Seul `small` signale une lacune de quatre mots. Le [vote par alignement](../../prosody_lab/a0c_rerun/README.md) exige l’accord d’au moins deux transcripteurs. Aucune omission n’est donc retenue. Pour le rendu découpé de Zonos v0.1, les [tests de référence](../../tests/test_p7_omission_control.py) montrent pourquoi les onze alertes de l’ancienne méthode par trigrammes tombent également à zéro après alignement.

La voix reste stable (`CONSISTENT`), mais trois notes concentrent 78,7 % de la mélodie. D’une syllabe à l’autre, la hauteur varie en moyenne de 1,03 demi-ton. Le rapport classe la mélodie `DRONE` et motive le rejet par la monotonie. L’affaiblissement en fin de lecture (`FADING`) est signalé à titre informatif. Le [schéma du banc](../../prosody_lab/bank_schema_v1.json) ne prévoit pas la valeur `DRONE`. D’où `prosody_verdict: null` dans la synthèse, où la décision `REJECT` reste visible.

### À quelle vitesse le moteur lit-il ?

Le facteur de temps réel (RTF) rapporte la durée du calcul à celle du son. Ici, 60,88 secondes de calcul produisent 146,75 secondes d’audio. Un RTF de 0,415 correspond donc à **2,41 secondes d’audio par seconde de calcul**. Le rapport de 11,5 obtenu avec le RTF historique de 4,775 compare les deux configurations. Les moteurs d’exécution diffèrent et on ne dispose que d’un rendu par configuration.

## Installation — Reconstituer la mesure hors ligne

Depuis ce dossier, avec Python et `jsonschema`, écrivez la nouvelle entrée dans un fichier distinct. Le [convertisseur](build_bank_entry.py) la valide contre le schéma commun. La comparaison finale porte sur les données indépendamment des fins de ligne.

```bash
python build_bank_entry.py --metrics zonos3-mini-a0c-metrics.json \
  --prosody prosody-verdict.json --out comparaison.json \
  --schema ../../prosody_lab/bank_schema_v1.json
python -c "import json; assert json.load(open('comparaison.json', encoding='utf-8')) == json.load(open('bank_entry.json', encoding='utf-8'))"
```

Pour une nouvelle synthèse, il faut disposer du texte de référence, du binaire natif, des poids et de la voix associée. Les WAV sont extérieurs au dépôt. Le [rejeu](zonos3_replay.py) a retrouvé [exactement les mêmes octets](replay-determinisme.json) pour le premier morceau de 149 caractères à graine fixée. Les autres morceaux restent à vérifier.

## Pour aller plus loin — Recherche

À l’écoute, une pause peut préparer une rupture du récit ou interrompre le sens en pleine proposition. Alignez les pauses sur le texte et faites annoter les ruptures gênantes à l’aveugle. Pour départager débit et monotonie, répétez la lecture sur d’autres passages en conservant la même découpe entre moteurs.

## Ressources — Tous niveaux

- Le [protocole d’écoute](../../../04-Voix/Audio-04-19-Evaluation-MOS-Python.ipynb) aide à recueillir les jugements avant de montrer les mesures aux auditeurs.
- Le [contrôle de prosodie](../../../../../../../scripts/tts_verification/verify_prosody.py) relie les mesures acoustiques à la décision prise sur un fichier audio.
