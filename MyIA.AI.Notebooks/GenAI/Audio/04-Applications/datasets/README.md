# Du texte au livre audio — Où commence la voix du personnage ?

[↑ Applications audio](../README.md) · [Lecture analytique](../04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb)

« Personne n’a vu Évariste ? » La question tient sur une ligne. Pour choisir une voix, il faut encore lire l’incise qui suit et remonter au paragraphe précédent pour savoir à qui renvoie « elle ». Une coupure au mauvais endroit suffit à séparer une réplique de l’indice qui permet de l’attribuer.

Le conte fictif de ce dossier donne un corrigé possible pour cette première scène. Les deux recueils permettent ensuite d’éprouver la même méthode sur des dialogues dont la typographie change d’une page à l’autre.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Pour entrer dans la scène**, lisez le début du conte avant d’ouvrir les fiches des voix.
- **Pour préparer un livre**, reproduisez le découpage et examinez la frontière entre deux fenêtres.
- **Pour évaluer les attributions**, comparez les indices laissés par la ponctuation avec ceux que fournit le récit.

## Parcours principal — Découverte

| Étape | Source | Ce qu'on y apprend |
|---|---|---|
| Distinguer récit et parole | [La Veilleuse de Bréhal](synthetic/persona_test_book.txt) | Séparer la question de l’incise, même quand les deux occupent le même paragraphe. |
| Distribuer les voix | [Catalogue des personnages](synthetic/persona_catalog.json) | Reconnaître le rôle du narrateur et associer à chaque personnage ses noms alternatifs et ses intentions de jeu. |
| Éprouver le repérage des répliques | [Le Horla, recueil de 1887](le_horla_1887.txt) | Chercher les changements de locuteur que suggèrent les doubles tirets en début de ligne. |
| Changer de convention | [Mlle Fifi, nouveaux contes](mlle_fifi_nouveaux_contes.txt) | Repérer le discours rapporté entre guillemets, y compris au milieu d’un récit. |

Le catalogue suit quatre voix fictives, dont celle du narrateur. Dans `canonical_speakers`, comparez le registre vocal (`voice_register`), les consignes habituelles de diction (`prosody_defaults`) et l’évolution des émotions (`emotional_arc`). Une même personne peut changer de ton en cours de scène sans changer de voix.

Le [carnet de distribution des voix](../04-Voix/Audio-04-09-Voice-Casting-Python.ipynb) montre comment transmettre les personnages et les répliques d’une étape à la suivante. Ses données proviennent de *Boule de Suif*. C’est aussi sur ce texte que la lecture analytique a produit les 342 segments, dont 39 de dialogue, repris pour la [synthèse](../04-Audiobook/Audio-04-11-Generation-TTS-Python.ipynb) puis la [compilation](../04-Audiobook/Audio-04-12-Compilation-Audio-Python.ipynb).

## Approfondissements — Du paragraphe à la fenêtre de lecture

Le [découpage](../v4/p2_segmentation.py) sépare les paragraphes sur deux sauts de ligne consécutifs et écarte les blocs vides. Chaque fenêtre accueille jusqu’à huit paragraphes. La suivante reprend les deux derniers pour conserver le contexte. Dans le conte, les fenêtres couvrent ainsi les paragraphes 1 à 8, 7 à 14, 13 à 20, puis 19 à 21. Le découpage s’arrête dès que la fin du texte est couverte.

| Texte | Paragraphes | Fenêtres | Lignes commençant par `--` | Guillemets ouvrants `«` |
|---|---:|---:|---:|---:|
| La Veilleuse de Bréhal | 21 | 4 | 12 | 0 |
| Le Horla | 1 503 | 251 | 452 | 350 |
| Mlle Fifi | 1 090 | 182 | 47 | 483 |

Une fenêtre est une unité de travail pour l’analyse. Elle peut contenir plusieurs répliques. Au raccord, un même paragraphe apparaît deux fois. Vérifiez que le livre audio final ne le fait entendre qu’une fois.

## Installation — Découper les textes hors ligne

Depuis la racine du dépôt, dans l’environnement Python de la série audio, cette boucle appelle directement la fonction de simulation du [pilote du livre audio](../../../../../scripts/genai/audiobook_pipeline.py). Elle ne sollicite aucun service de synthèse.

```python
from scripts.genai.audiobook_pipeline import V4_DIR, dry_run_p2

for path in sorted((V4_DIR / "datasets").rglob("*.txt")):
    stats = dry_run_p2(path)
    text = path.read_text(encoding="utf-8")
    print(path.name, stats["paragraphs"], stats["chunks"],
          sum(line.startswith("--") for line in text.splitlines()), text.count("«"))
```

Pour passer par la commande `--dry-run --book`, préparez d’abord le contexte narratif du livre. Le pilote vérifie la présence de `v4/outputs/narrative_context.json` avant d’entrer dans la segmentation, même en simulation. Un calcul de fenêtres laisse encore à faire l’attribution des répliques et la génération sonore.

## Pour aller plus loin — Recherche

Essayez de retrouver les paroles avec le seul critère du double tiret. Dans *Mlle Fifi*, les guillemets ouvrants sont bien plus fréquents que les lignes ainsi marquées. Annotez à la main une page de chaque recueil. Combien de répliques échappent à la règle ? Parmi les guillemets, lesquels introduisent une citation que la voix narrative devrait conserver ?

## Ressources — Tous niveaux

- Les textes littéraires de Guy de Maupassant (1850–1893) proviennent des éditions numériques [Le Horla, nº 10775](https://www.gutenberg.org/ebooks/10775) et [Mlle Fifi, nº 11597](https://www.gutenberg.org/ebooks/11597) du Projet Gutenberg. Les fichiers locaux conservent le corps des œuvres, sans les en-têtes ni les tables éditoriales. Conservez ces références avec les textes.
- Ces œuvres relèvent du domaine public en France et dans l’Union européenne. Les notices indiquent leur statut aux États-Unis. Vérifiez les règles du territoire de diffusion. Le conte et son catalogue ont été créés pour cet exercice.
- Le [schéma des voix](../v4/schemas.py) précise les champs de `SpeakerCatalog` et de `CharacterProfile`.
