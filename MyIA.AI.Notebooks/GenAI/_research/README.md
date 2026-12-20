# Atelier de recherche — que permet de conclure une mesure ?

[↑ IA générative](../README.md) · [Tokenisation et mémoire sémantique](../RAG-et-Memoire-Semantique/README.md) · [Série ICT](../../IIT/ICT-Series/README.md)

Comment un programme peut-il reproduire **83 découpages sur 83** et en manquer sept sur un jeu de 50 exemples déjà inclus dans les essais ? Dans le carnet sur la tokenisation, les deux comptages sont justes. Entre les deux, on a changé de référence.

Ce dossier réunit les traces d'expériences qui aident à décider ce que les séries voisines peuvent reprendre. Chaque document répond à une question distincte. Avant de citer un résultat, retrouvez la référence utilisée, les conditions de l'essai et la sortie qui porte la mesure.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture). Les parcours étudiants se trouvent dans les séries voisines. Le tableau oriente vers les pièces de l'atelier. Les sections suivantes expliquent ce qui limite la portée de chaque résultat. Pour étudier les méthodes dans un ordre progressif, rejoignez les [carnets de tokenisation](../RAG-et-Memoire-Semantique/04-Tokenisation-From-Scratch-CSharp.ipynb) ou les [expériences sur les représentations internes](../../IIT/ICT-Series/lentilles/ICT-21-SAETrajectoires-Python.ipynb).

| Question de recherche | Document | Ce qu'on y apprend |
|---|---|---|
| Deux moteurs donnent-ils exactement les mêmes identifiants ? | [Découpage BPE en C# et moteur de référence](Research-01-RAG04-BPE-Parite-Natif-vs-Qwen-CSharp.ipynb) | Comment identifier la configuration qui change le traitement des symboles spéciaux. |
| Le service interrogé a-t-il produit un résultat exploitable ? | [Essais de génération d'images et de vidéo](e2e_quant_validation.ipynb) | Comment distinguer une réponse du serveur d'une génération réussie. |
| Quelles représentations internes peut-on déjà comparer ? | [Inventaire des autoencodeurs parcimonieux](qwen_sae_inventory.md) | Quelles tailles disposent de traces locales et lesquelles sont seulement documentées. |

## Approfondissements — Recherche

### Deux références pour un même texte

Le premier carnet compare les identifiants obtenus par fusion de paires d'unités (*BPE*). Il commence par une phrase simple, « Le corbeau tient un fromage. » Le vocabulaire et les règles de fusion ne suffisent pas à reproduire le découpage. Il faut aussi préciser comment normaliser les caractères, où couper avant les fusions, comment représenter les octets et quels symboles traiter d'un seul bloc.

Le corpus associe 50 exemples du carnet de tokenisation à 33 cas limites. Le moteur de référence charge le seul fichier `tokenizer.json` de Qwen3.5-0.8B. La première version C# rejoint ce moteur dans 8 cas sur 83. Après prise en compte de la normalisation NFC, du prédécoupage, de la représentation des octets et des 26 symboles ajoutés dans le fichier, les 83 suites d'identifiants concordent.

Pour la dernière comparaison, les réponses attendues sont celles que le cours a enregistrées avec ses 50 exemples. La version C# en retrouve 43. Les sept écarts concernent l'audio et la synthèse vocale. Les symboles correspondants figurent dans `tokenizer_config.json` et sont absents des ajouts de `tokenizer.json`. Le moteur de référence présente lui-même ces sept écarts. Le choix du fichier de configuration fait donc partie du résultat à transmettre.

Sur un texte de 1 611 caractères, le carnet relève des médianes de 0,133 ms en C# natif et de 0,593 ms en passant par PythonNet. Ces durées caractérisent cet appel local. Elles ne mesurent ni le chargement complet d'un modèle ni la génération de texte.

### Lire la réponse de chaque service

L'essai de mai 2026 conserve la réponse du service de génération à côté du contrôle de disponibilité. Un serveur peut répondre à une requête de santé puis rejeter le travail demandé. C'est ce qui arrive au deuxième essai.

| Configuration décrite dans le carnet | Résultat enregistré | Portée du constat |
|---|---|---|
| Z-Image Turbo en `bfloat16` | Image de 1 024 × 1 024 pixels en 98 secondes | Une génération a abouti dans cet environnement. |
| Qwen Image Edit 2509, fichier de poids FP8 | Requête refusée avec HTTP 400 | Aucune image produite. Le scénario soumis part d'un texte seul, sans image à modifier. |
| Wan2.1, génération vidéo | Authentification refusée avec HTTP 401 | Aucune vidéo produite et aucune durée de génération mesurable. |

Certains messages imprimés emploient encore les libellés `GGUF Q4_K_M` et `INT4`. Lisez la configuration décrite au début de chaque essai et le détail de la réponse avant d'attribuer une performance à un format de poids. Les relevés de mémoire graphique portent sur la carte entière à deux instants. Ils ne donnent pas le pic de mémoire propre à la requête.

### Passer d'un modèle recensé à une trace mesurée

Un autoencodeur parcimonieux représente chaque activation par un petit nombre de composantes choisies dans un dictionnaire plus large. L'inventaire rapporte des mesures sur 2 699 unités de texte pour deux modèles de la famille Qwen3.5. Le réglage conserve 50 composantes par unité. En réunissant toutes les positions, combien de composantes différentes a-t-on vues au moins une fois ?

| Modèle | Largeur du dictionnaire | Composantes observées dans la trace du modèle entraîné |
|---|---:|---:|
| 2B | 32 768 | 16 636 |
| 9B | 65 536 | 20 786 |

Une composante absente de cet échantillon peut s'activer sur d'autres textes. Avant de comparer ces nombres, examinez aussi la largeur du dictionnaire et les traces de contrôle. L'inventaire répertorie enfin un modèle à mélange d'experts, 35B-A3B, sur la foi de sa fiche. Il ne présente pas d'extraction locale correspondante. Le nombre de paramètres actifs pour une unité de texte ne suffit pas à prévoir la mémoire nécessaire au chargement de l'ensemble des poids.

## Conditions de reproduction — Pratique

- **Tokenisation.** Le carnet C# utilise .NET Interactive, le [chargeur PythonNet](../../Config/PythonNetLoader.cs) et `tokenizers` côté Python. Pour reproduire la comparaison, conservez la révision des deux fichiers et vérifiez leurs empreintes comme dans les premières cellules.
- **Génération.** Les sorties se consultent sans serveur. Une nouvelle exécution nécessite les services locaux, les modèles, les ressources graphiques et les autorisations adaptés à chaque requête. Les ports de l'essai décrivent la machine utilisée à cette date.
- **Représentations internes.** Les [traces conservées](../../IIT/ICT-Series/traces/), le [module de lecture](../../IIT/ICT-Series/ict/sae_traces.py) et ses [tests](../../IIT/ICT-Series/tests/test_sae_traces.py) permettent d'examiner les mesures disponibles avant d'envisager une nouvelle extraction.

## Ressources

- [Comparer plusieurs tokeniseurs en C#](../RAG-et-Memoire-Semantique/04b-Tokenisateurs-Compares-CSharp.ipynb) prolonge la question des unités de découpage.
- [Trajectoires des autoencodeurs](../../IIT/ICT-Series/lentilles/ICT-21-SAETrajectoires-Python.ipynb) et [comparaison des représentations](../../IIT/ICT-Series/lentilles/ICT-SAE-JLens-TeteATete-Python.ipynb) donnent le contexte des mesures de l'inventaire.
- [Panorama des corpus d'arguments fallacieux](../FallacyDetection/Fallacy-02-fallacy-datasets-landscape-Python.ipynb) situe une autre utilisation de cet inventaire.
