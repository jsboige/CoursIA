# Voix · Qui parle, et comment le sait-on ?

[← Applications audio](../README.md) · [↑ Audio](../../README.md) · [Livre audio →](../04-Audiobook/README.md)

Fermez les yeux pendant un échange entre le comte de Bréville et Monsieur Loiseau. Si le narrateur cesse d’annoncer les noms, distinguez-vous encore les deux interlocuteurs ? Dans l’une des distributions de *Boule de suif*, ils partagent la même voix de synthèse. Le texte, le rythme et l’intonation doivent alors porter la différence entre les personnages.

Pour réaliser un livre audio, il faut d’abord obtenir des prises comparables, puis attribuer les rôles et enfin vérifier ce qu’entendent les auditeurs. La série vous propose de faire chacune de ces opérations en gardant une trace des décisions. Une voix qui lit très bien une description peut devenir difficile à reconnaître dans un dialogue.

Une pratique des tableaux en Python et une première [synthèse vocale](../../01-Foundation/README.md) suffisent pour entrer dans le parcours. Pour interpréter le dernier carnet, revoyez la moyenne, la dispersion et l’intervalle de confiance.

## Comment lire ce README — Découverte

[Choisissez votre vitesse de lecture](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

- **Découverte** — Écoutez une narration et un dialogue dans 07, puis essayez de reconnaître les personnages de 09.
- **Licence** — Suivez le parcours principal. Les numéros reprennent la progression des applications audio.
- **Recherche** — Examinez en 19 ce qu’on peut conclure des notes simulées, puis dessinez votre propre séance d’écoute.

## Parcours principal — Licence

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 07 | [Comparer des voix de synthèse](Audio-04-07-TTS-Voice-Benchmark-Python.ipynb) | Constituer une grille commune et vérifier quelles prises sont réellement disponibles. | Licence | [Prises](#prises-comparables) |
| 09 | [Distribuer les rôles](Audio-04-09-Voice-Casting-Python.ipynb) | Passer d’une fiche de personnage à un essai d’interprétation et repérer les voix partagées. | Licence | [Distribution](#distribution-des-rôles) |
| 19 | [Évaluer la qualité perçue](Audio-04-19-Evaluation-MOS-Python.ipynb) | Organiser une écoute, agréger les notes et préciser la portée d’un score moyen. | Licence avancée | [Écoute](#séance-découte) · [Signal](#signal-et-perception) |

## Approfondissements — Licence avancée

### Prises comparables

En 07, les services répondent au contrôle de disponibilité. Pourtant, à la demande de synthèse, Qwen3 renvoie une erreur d’autorisation HTTP 401 sur la narration, le dialogue et le monologue. Pour comparer les écoutes enregistrées, il reste les rendus de Kokoro et de `tts-1`. La grille prévue pour trois moteurs comporte donc des cases qu’il faudra remplir avant une séance complète.

Sur la narration, Kokoro livre son fichier en 3 407 ms et `tts-1` en 3 924 ms. Sur le dialogue, l’ordre s’inverse, avec 3 562 et 3 193 ms. Avant d’accorder du poids aux moyennes, examinez la longueur des textes, les voix sélectionnées et la durée de l’enregistrement obtenu. Le temps de réponse inclut les conditions du service au moment de la demande.

Écoutez maintenant le même passage sans afficher le nom du moteur. À quel endroit respirez-vous spontanément en le lisant ? La synthèse y marque-t-elle une pause ? Notez l’instant et les mots concernés. Vous aurez un exemple à discuter quand deux auditeurs donneront des notes différentes.

### Distribution des rôles

La [lecture analytique de 08](../04-Audiobook/Audio-04-08-Lecture-Analytique-Python.ipynb) fournit les fiches des personnages. En 09, la vérification initiale retrouve les neuf références attendues. La séance de synthèse livre deux prises par personnage, avec cinq voix distinctes pour Kokoro et quatre pour `tts-1`. Dans la distribution Kokoro, le comte, Monsieur Loiseau et Cornudet ont tous reçu `bm_george`. Essayez d’abord leurs répliques isolées, puis deux répliques successives. La seconde écoute met à l’épreuve la clarté du changement de locuteur.

Un cas mérite de rouvrir le texte. Pour Mme Loiseau, le carnet emploie la phrase de secours « Bonjour, je suis un personnage de cette histoire. » Le fichier existe, mais sa brièveté prive le détecteur mélodique d’une partie des observations nécessaires. Il faut donner au personnage une véritable tirade avant de juger sa voix sur le même pied.

Le [module d’analyse mélodique](../v4/prosody_lab/syllable_pitch.py) suit la hauteur syllabe par syllabe. Le carnet vérifie sa réaction sur une voix artificiellement monotone avant de l’appliquer aux prises. Une grande étendue mélodique renseigne sur les variations de hauteur. Pour décider si ces variations conviennent au personnage, reprenez la scène et l’intention du dialogue. Le tableau CSV et la configuration JSON permettent de reporter la distribution choisie dans le [livre audio](../04-Audiobook/README.md).

### Séance d’écoute

Le [protocole de notation](../../../../../scripts/tts_verification/mos_protocol.py) reprend la grille de 07. On note de 1 à 5 le naturel, le français, l’intelligibilité, l’expressivité et la fidélité. Le carnet mélange l’ordre de présentation avec une graine connue et signale une prise de référence. Les fiches sont encore vierges à ce stade.

L’exemple qui suit utilise **des notes fictives**. Sur sept profils simulés, la règle de filtrage en écarte un. Le score moyen d’opinion (MOS) vaut 3,575. L’intervalle à 95 % va de 3,279 à 3,870. Pour savoir à quoi s’applique cette précision, regardez le calcul. Il prend pour observations les neuf moyennes d’essai, tous textes et systèmes confondus. Les mêmes profils ont jugé plusieurs prises. Cet intervalle ne donne donc ni l’incertitude propre à une voix ni celle d’une différence entre moteurs.

Refaites l’agrégation en conservant le profil écarté, comme le propose l’exercice. La moyenne se déplace-t-elle de la même façon pour tous les textes ? Ce contrôle permet de discuter le choix de la règle de filtrage avant de recueillir de vraies notes.

### Signal et perception

La dernière expérience part d’une alternance de deux voyelles produite artificiellement. Elle donne un signal auquel on applique du bruit, un filtrage ou un écrêtage. L’indice STOI estime dans quelle mesure les variations temporelles utiles à l’intelligibilité sont préservées. La distance log-spectrale mesure l’écart entre les spectres sur une échelle logarithmique.

![Les barres bleues représentent l’indice STOI et les rouges la distance log-spectrale pour les mêmes dégradations.](assets/readme/ecoute.png)

Un filtre passe-bas à 3 kHz donne un STOI de 0,9988 malgré une distance de 33,63 dB. Avec l’écrêtage, la distance tombe à 20,71 dB et le STOI à 0,5688. Selon la grandeur retenue, l’ordre des deux transformations s’inverse. Demandez à un auditeur de distinguer les deux voyelles, puis de juger leur timbre. Obtiendrez-vous le même ordre pour ces deux tâches ?

## Installation — tous niveaux

Depuis le dépôt, préparez un noyau Python selon le [guide GenAI](../../../00-GenAI-Environment/README.md) et les [dépendances audio](../../../requirements-audio.txt). Conservez l’arborescence du dépôt pour que les carnets retrouvent le module de prosodie et le protocole de notation.

- **07 et 09** — Vérifiez les services de synthèse, les voix installées et les variables `TTS_API_URL` et `TTS_API_KEY`. Pour 07, vérifiez aussi `TTS_MULTI_URL` et `OPENAI_API_KEY`. Les services distants peuvent facturer les appels.
- **09** — Le mode `P1_MODE=pipeline` attend les fichiers de 08. Pour une étude indépendante, choisissez explicitement `P1_MODE=demo` avant l’initialisation.
- **19** — Prévoyez NumPy, SciPy, PyTorch, TorchMetrics, `pystoi` et Matplotlib. Le calcul du MOS utilise la grille du carnet 07. Les mesures sur le signal artificiel se font sans service de synthèse.

## Pour aller plus loin — Recherche

Préparez deux distributions de la même scène. Dans l’une, deux interlocuteurs partagent une voix. Dans l’autre, chacun a la sienne. Gardez le texte, l’ordre des répliques et les pauses identiques. Faites varier l’ordre des versions entre auditeurs. Après chaque réplique, relevez le personnage reconnu et le degré de confiance, puis demandez une note de naturel. Une distribution peut-elle faciliter l’identification sans améliorer cette note ?

## Ressources — tous niveaux

- [Provenance du graphique](assets/readme/MANIFEST.md) et [méthodes d’évaluation subjective de la qualité vocale](https://www.itu.int/rec/T-REC-P.800/fr).
- [Audio avancé](../../02-Advanced/README.md) pour explorer les paramètres de l’interprétation.
- [Orchestration audio](../../03-Orchestration/README.md) pour intégrer ces choix à une chaîne de production.
