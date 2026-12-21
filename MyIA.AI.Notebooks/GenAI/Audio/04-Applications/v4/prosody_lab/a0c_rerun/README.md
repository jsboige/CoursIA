# Vérifier une lecture longue — Quel passage manque à l’appel ?

[↑ Applications audio](../../../README.md) · [Retrouver les relevés de référence](../../tests/fixtures/README.md)

Sur une page bien lue, la disparition d’une phrase courte peut changer le sens du récit tout en laissant un excellent score moyen. À l’inverse, une transcription de quatre mots qui en perd un affiche déjà 25 % d’erreur. Comment retrouver l’endroit précis où reprendre l’écoute ?

Ce dossier propose deux manières de refaire la lecture de l’extrait C et une méthode commune pour la contrôler. Le taux d’erreur résume les écarts sur toute la page. L’alignement les situe dans le texte. Le vote de plusieurs transcripteurs permet ensuite de choisir les passages à vérifier en priorité.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour comprendre le vote**, essayez l’exemple en quatre mots. Il fonctionne sans fichier son.
- **Pour refaire une lecture**, choisissez le paramètre à étudier avant de lancer la synthèse.
- **Pour examiner une alerte**, cherchez les transcriptions qui la confirment puis revenez au son.

## Parcours principal — Découverte

| Étape | Script | Ce qu'on y apprend |
|---|---|---|
| Retirer une consigne | [Lecture neutre avec Qwen3-TTS](rerun_a0c_neutral_qwen3.py) | Étudier l’effet du retrait de la consigne de jeu, à voix et texte fixés. |
| Raccourcir la séquence | [Lecture par phrases avec Chatterbox](rerun_a0c_chatterbox_chunked.py) | Suivre une même voix en utilisant la première phrase synthétisée comme référence pour les suivantes. |
| Vérifier le texte entendu | [Transcription et alignement](measure_3asr.py) | Localiser les lacunes communes, retrouver les mots concernés et examiner la prosodie séparément. |

La lecture neutre passe `instruct=None` au [client CustomVoice](../bakeoff_large/clients/qwen3_tts_customvoice.py). La consigne initiale portait à la fois sur la voix posée, le débit lent et le ton narratif. Pour isoler le seul effet du débit, il faudrait conserver les autres indications.

L’autre script coupe le texte quand un point, un point d’exclamation ou un point d’interrogation précède un espace ou un saut de ligne. Relisez les frontières autour des abréviations. Une coupure accidentelle modifie ce que le moteur reçoit.

Les scripts fournissent le protocole. Les WAV et les relevés finaux de ces deux reprises ne figurent pas dans ce dossier. Une amélioration du débit ou de la continuité de la voix reste à mesurer.

## Approfondissements — Deux lectures de la même erreur

Le taux d’erreur sur les mots (WER) divise le nombre minimal d’insertions, de suppressions et de substitutions par la longueur de la référence en mots. Le script normalise le texte en Unicode NFC, passe en minuscules et remplace les caractères non alphanumériques par des espaces. Ainsi, « l’orage » compte ici pour deux mots. Un seuil de 15 % appliqué à ce calcul perd son sens si l’on change la façon de compter.

Pour repérer les omissions, le script recourt à un autre alignement, `SequenceMatcher`. Il examine les suppressions d’au moins trois mots et les remplacements où la référence dépasse l’hypothèse d’au moins trois mots. Deux transcripteurs au moins doivent signaler des passages qui se recouvrent sur trois mots ou plus. Lorsqu’il réunit les alertes qui se chevauchent, le script privilégie le plus long des intervalles candidats. La zone à réécouter peut donc déborder de la partie commune.

## Installation — Refaire le vote avec Python

Depuis ce dossier, l’expérience utilise uniquement la bibliothèque standard. Deux hypothèses identiques simulent un accord, la troisième conserve la référence entière.

```python
from measure_3asr import _deletion_runs, _lev, _normalize_words, _vote_omissions

reference = _normalize_words("un deux trois quatre")
for phrase in ("un deux quatre", "un"):
    mots = _normalize_words(phrase)
    pertes = _deletion_runs(reference, mots)
    votes = _vote_omissions({"a": pertes, "b": pertes, "c": []})
    print(_lev(reference, mots), votes)
```

Le premier essai donne `0.25` et une liste vide. Le second donne `0.75` et l’intervalle `[1, 4[`, soit « deux trois quatre », confirmé par `a` et `b`. Dans les deux cas, on connaît exactement les mots retirés. Face à un enregistrement, deux transcripteurs peuvent commettre la même erreur.

### Passer à un enregistrement

Préparez le texte et un répertoire de sortie distinct pour chaque essai. Les scripts de synthèse prennent `--text-file` et `--out-dir`. Lancez-les séparément dans leurs environnements respectifs avec les poids correspondants. Conservez le WAV et le fichier de mesures produit avec lui. Pour analyser un rendu, installez aussi `faster-whisper` et les dépendances du [contrôle prosodique](../../../../../../../scripts/tts_verification/verify_prosody.py).

Le script enrichit le JSON **sur place**. Voici un exemple en Bash pour un essai Qwen, avec le texte dans `extrait.txt` et les sorties dans `essai/`.

```bash
cp essai/A0C-qwen3tts-customvoice-neutral-metrics.json essai/mesure.json
python measure_3asr.py --wav essai/A0C-qwen3tts-customvoice-neutral.wav \
  --ref-text-file extrait.txt --metrics-json essai/mesure.json \
  --asr-models tiny large-v3 large-v3-turbo --device cuda
```

Ces trois modèles sont les choix par défaut. Relisez `wer.by_model`, les hypothèses complètes de `wer.hyps_full` et les passages de `omissions.segments`. Vérifiez aussi si `prosody` contient un résultat exploitable ou une erreur de mesure.

## Pour aller plus loin — Recherche

Comparez deux lectures avec le même jeu de transcripteurs. Faites écouter les passages signalés et quelques passages tirés au hasard. Les premiers permettent d’estimer combien d’alertes correspondent à une vraie lacune. Les seconds donnent une chance de découvrir celles qui ont échappé au vote.

## Ressources — Tous niveaux

- Les [tests du contrôle des omissions](../../tests/test_p7_omission_control.py) donnent des exemples de lacunes séparées, de substitutions et de désaccords.
- Les [mesures ZONOS3-Mini](../../mesures/zonos3/README.md) illustrent le cas d’un passage signalé par un seul transcripteur. Le jeu de modèles y inclut `small` à la place de `large-v3-turbo`.
