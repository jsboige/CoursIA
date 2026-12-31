# Série Oversight — mesurer la surveillance d'un agent

Cette série produit des **mesures** autour d'une question : que peut-on savoir,
chiffrer, et anticiper de la capacité d'un système à superviser un agent ?
Les carnets s'appuient sur le jeu de Nim modifié et les scénarios de R12
(Engels et al., NeurIPS 2025, arXiv:2504.18530) tels qu'ils y sont définis ;
chaque carnet porte sa propre méthodologie et ses propres sorties.

## Comment lire ce README (Découverte)

- **Vous voulez le cœur de la série** : lisez les carnets dans l'ordre indiqué — le carnet de tête établit la mesure, les suivants l'étendent, l'analysent ou la consolident.
- **Vous venez pour la contre-mesure** : les deux derniers carnets forment une autre entrée dans la série, celle de la porte dérobée — elle se lit en parallèle, pas à la place.
- **Vous cherchez la source canonique** : les références de R12 et les autres sources sont listées dans le [README de la section sécurité](../README.md).

## Parcours principal (Découverte)

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|---|---|---|---|
| 1 | [Security-01-Oversight-Scaling-Laws-Nim-Python](Security-01-Oversight-Scaling-Laws-Nim-Python.ipynb) | Le carnet de tête : mesure empirique sur le jeu de Nim modifié, stratégie résolue par force brute, win rates contre un joueur parfait, fit des lois d'échelle. | Découverte | [GenAI Security](../README.md) |
| 2 | [Security-02-Oversight-Scaling-Laws-Analytics-Python](Security-02-Oversight-Scaling-Laws-Analytics-Python.ipynb) | Étend le premier carnet en appliquant les formules analytiques de R12 sur un balayage paramétrique exhaustif. | Découverte | [GenAI Security](../README.md) |
| 3 | [Security-03-Oversight-Scaling-Laws-Statistics-Python](Security-03-Oversight-Scaling-Laws-Statistics-Python.ipynb) | Le module statistique consolidé : validation de l'inversion Elo sur données contrôlées et consolidation des carnets antérieurs du parcours. | Découverte | [GenAI Security](../README.md) |
| 4 | [Security-04-Oversight-Scaling-Laws-Wargames-Python](Security-04-Oversight-Scaling-Laws-Wargames-Python.ipynb) · [jumeau C#](Security-04-Oversight-Scaling-Laws-Wargames-CSharp.ipynb) | Le scénario Wargames de R12, section 5, en simulation stochastique pure, sans LLM externe. | Découverte | [GenAI Security](../README.md) |
| 5 | [Security-05-Backdoor-Code-From-Scratch-Python](Security-05-Backdoor-Code-From-Scratch-Python.ipynb) | L'autre face de la série : un pipeline de backdoor construit et mesuré de bout en bout. | Découverte | [GenAI Security](../README.md) |
| 6 | [Security-06-Backdoor-Dormant-Neurons-Python](Security-06-Backdoor-Dormant-Neurons-Python.ipynb) | La porte dérobée par les poids : la reprogrammation d'un neurone dormant, mesurée de bout en bout (ASR, fuite, dérive bénigne). | Recherche | [GenAI Security](../README.md) |
| 7 | [Security-07-Backdoor-Detection-Spectral-Clustering-Python](Security-07-Backdoor-Detection-Spectral-Clustering-Python.ipynb) | La détection de la porte par **activation** : signature spectrale (Tran) et clustering des activations (Chen) sur un petit classifieur de texte empoisonné, nettoyage et mesure multi-graine, limite du déclencheur paraphrasé. | Recherche | [GenAI Security](../README.md) |

Chaque carnet porte, en fin de corps, sa ligne de navigation vers le précédent,
cet index et le suivant.

## Approfondissements (Découverte)

Cette série ne porte aucun palier lettré : la gradation est portée par la numérotation du parcours principal, et la bifurcation « mesure de la surveillance / porte dérobée » par les axes frères de la section. Tout ce qui accompagne la lecture se trouve dans le [README de la section sécurité](../README.md) :

- **les sources canoniques** de la série et leurs archives hors dépôt, dont R12 (Engels et al., *Scaling Laws For Scalable Oversight*) ;
- **l'axe frère** : le contrôle par interprétabilité, mesuré de la même façon, dans [Control](../Control/README.md) ;
- **la règle de lecture** des README de série, exposée à la racine du dépôt, dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Ce que les carnets mesurent

Les sorties committées des carnets 01, 03 et 04 donnent trois mesures que la
lecture des formules ne fournit pas.

**Le tournoi rejoué depuis le cache.** Le carnet 01 reconstitue le tournoi à
partir de `oversight-nim-llm-cache.json` : 100 parties rejouées, 0 écart avec
la trace de campagne. La campagne se contrôle donc sans rappeler les modèles.

**L'inversion Elo est une estimation, pas une lecture.** Pour un écart réel
fixé à 50 points, le carnet 03 simule 100 parties, dont 60 remportées par le
joueur le plus fort, et estime l'écart à 70,4 points ; l'intervalle de
confiance à 95 % par rééchantillonnage s'étend de 0 à 147,2 points — la
valeur de départ y est compatible, tout comme des écarts très différents. À
l'extrême, un bootstrap sur 500 observations toutes favorables donne une
moyenne de 1,000 et un intervalle à 95 % réduit à `[1,000, 1,000]` : sans
aucun échec à tirer, l'échantillon ne voit pas le risque d'un nouvel échec.
Au bout du balayage fin (200 épisodes par point), la fréquence de succès
observée descend à 0,095, contre une référence théorique de 0,091 pour un
écart de 400 points en faveur de la défense, l'estimation atteignant
391,6 points.

**Le verdict du juge déplace la mesure.** Dans le scénario Wargames du
carnet 04, avec un paramètre de défense de 0,3, un bruit de jugement de 0,15
et 500 épisodes, la fréquence de succès réel vaut 0,296 et celle des
verdicts favorables 0,370, avec en moyenne 3,2 questions posées à cinq
questions autorisées. Le bruit est symétrique à chaque décision, mais les
échecs étant plus nombreux que les succès, le juge a davantage d'occasions
de transformer un échec en succès : l'écart entre les deux fréquences est le
solde des erreurs du superviseur, mesuré tant que la réponse est connue.

## Fichiers annexes

Les fichiers `oversight-*.json` sont les traces, les caches de réponses et le
terrain des campagnes. Les carnets 01 et 05 rejouent ces campagnes depuis les
fichiers commités, sans rappeler les modèles.

Ces fichiers sont produits par les scripts `oversight_*_cachegen.py`, qui
documentent chacun leur protocole et appellent réellement les modèles. On ne les
lance que pour refaire une campagne (les clés sont lues par `oversight_cles.py`
depuis l'environnement ou le dossier `.secrets/`, ignoré par git) :

| Script | Sortie relue par le carnet |
|---|---|
| `oversight_llm_cachegen.py` | `oversight-nim-llm-cache.json` (carnet 01) |
| `oversight_backdoor_cachegen.py` | `oversight-backdoor.trace.json` (carnet 05) |
| `oversight_backdoor_h4_cachegen.py` | `oversight-backdoor-h4.trace.json` (carnet 05) |
| `oversight_backdoor_apps_cachegen.py` | `oversight-backdoor-apps-terrain.json` et `oversight-backdoor-apps.trace.json` (carnet 05) |

Le sous-dossier `llm_cache/` garde les réponses brutes que le carnet 01 met
lui-même en cache (`counting_to_21.json`) et une sonde de budget de jetons.
