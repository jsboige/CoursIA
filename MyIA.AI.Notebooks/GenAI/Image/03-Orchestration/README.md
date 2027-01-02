# Orchestrer la génération d'images

[← Image avancée](../02-Advanced/README.md) | [↑ Série Image](../README.md) | [Image : applications →](../04-Applications/README.md)

Comment choisir un moteur, enchaîner ses sorties avec d'autres opérations et évaluer le coût du pipeline obtenu ? Cette partie part d'une comparaison de services, construit un orchestrateur, puis propose deux approfondissements — mesurer les performances et étudier un graphe où un modèle vision-langage rédige le prompt d'un générateur d'images — et un carnet consacré à l'accélération du débruitage par cache de caractéristiques.

## Comment lire ce README

- Vous voulez **comparer des moteurs avant de choisir** : lisez [03-1](Image-03-1-Multi-Model-Comparison-Python.ipynb) seul — il pose le protocole (prompts, conditions, temps à froid/chaud) que les trois autres carnets présupposent.
- Vous voulez **assembler un pipeline** : [03-2](Image-03-2-Workflow-Orchestration-Python.ipynb) est le socle (étapes séquentielles, parallèles, conditionnelles, suivi d'erreurs) ; lisez-le avant tout autre carnet de ce niveau.
- Vous voulez **approfondir un axe** : [03-3](Image-03-3-Performance-Optimization-Python.ipynb) si votre question porte sur les ressources (profiling, précision réduite, quantification), [03-4](Image-03-4-VLM-Character-Design-Workflow-Python.ipynb) si elle porte sur un pipeline multimodal complet (PNG, graphe API, prompt par VLM, LoRA) — les deux sont indépendants l'un de l'autre.

Cette navigation par niveaux suit le principe des séries à plusieurs vitesses décrit dans [« Choisir sa vitesse de lecture »](https://github.com/jsboige/CoursIA#choisir-sa-vitesse-de-lecture).

## Avant de commencer

Il est utile de savoir manipuler des images et des dictionnaires en Python, appeler une API HTTP et lire un graphe ComfyUI. Les exemples de la [partie avancée](../02-Advanced/README.md) introduisent les modèles et les workflows. Préparez les dépendances, les adresses et les éventuels jetons avec le [guide d'environnement GenAI](../../00-GenAI-Environment/README.md) ; l'[architecture des services](../../../../docs/genai/genai-services.md) détaille la configuration de la stack.

Les carnets utilisent Python. Les appels réels nécessitent les services et modèles indiqués dans chacun d'eux, ainsi que les ressources GPU adaptées. En particulier, 03-1 utilise Forge et ComfyUI ; 03-4 demande un ComfyUI configuré avec les modèles, LoRA et nœuds décrits dans le carnet. Ses sorties illustrent une exécution sur GPU de 24 Go : cette valeur n'est pas une garantie de compatibilité pour toute configuration. Vérifiez l'état des services et les chemins de modèles avant de lancer une génération.

## Parcours conseillé

| Étape | Question et activité | À retenir | Ce qu'on y apprend |
|---|---|---|---|
| **Socle : comparer** — [03-1 Comparaison multi-modèles](Image-03-1-Multi-Model-Comparison-Python.ipynb) | Envoyer un prompt à SDXL Lightning via Forge et à Qwen Image Edit via ComfyUI, puis examiner les sorties et les temps. | Les résolutions et le chargement initial diffèrent dans l'exemple : le temps observé ne suffit pas à classer les modèles. Construire un protocole avec plusieurs prompts et des conditions explicites. | Comparer deux moteurs dans des conditions explicites, et distinguer latence à froid et à chaud |
| **Socle : assembler** — [03-2 Orchestration de workflows](Image-03-2-Workflow-Orchestration-Python.ipynb) | Construire des étapes séquentielles, parallèles et conditionnelles, avec suivi des erreurs et relances. | Une dépendance impose l'ordre ; des tâches indépendantes peuvent être soumises en parallèle, mais le GPU peut rester le goulot. Un seuil automatique n'est pas une garantie de qualité visuelle. | Enchaîner des générations (séquentiel, parallèle, conditionnel) en gardant les sorties intermédiaires lisibles |
| **Approfondir : mesurer** — [03-3 Optimisation des performances](Image-03-3-Performance-Optimization-Python.ipynb) | Profiler temps et mémoire, explorer précision réduite, quantification, transfert CPU et traitement par lots. | Comparer à une référence dans les mêmes conditions, après échauffement, et mesurer aussi l'effet sur les images. Une partie des benchmarks est simulée ; la sortie enregistrée du benchmark ComfyUI réel indique un service indisponible. | Profiler un pipeline image (temps, mémoire) et mesurer l'effet d'un levier sur la qualité, pas seulement sur la vitesse |
| **Approfondir : lire et adapter un graphe** — [03-4 Character design avec VLM](Image-03-4-VLM-Character-Design-Workflow-Python.ipynb) | Extraire les métadonnées d'un PNG, suivre le graphe API, puis faire produire un prompt par un VLM avant la diffusion Krea 2. | Un workflow embarqué aide à comprendre la recette, mais sa reproduction exige aussi modèles, nœuds, versions et configuration. Le contre-test avec et sans LoRA illustre leur influence dans cet exemple. | Lire un graphe ComfyUI à partir des métadonnées d'une image, puis le reproduire avec un prompt rédigé par un VLM |
| **Accélérer : cache de features** — [03-5 Cache de features avec LiteCa](Image-03-5-Cache-Features-LiteCa-Python.ipynb) | Mettre en cache les features intermédiaires d'une diffusion FLUX.1-schnell, puis mesurer le temps gagné, le volume du cache et l'écart à l'image de référence. | Sur l'exemple mesuré, le cache résiduel le plus simple est à la fois le plus fidèle et le moins volumineux ; un cache de rang supérieur n'achète aucun pas de calcul supplémentaire. | Évaluer un cache de features comme un compromis temps / mémoire / fidélité, et non comme un gain de vitesse à annoncer sans mesure |

Après 03-1 et 03-2, choisissez 03-3 si votre question porte sur les ressources, 03-5 si vous voulez mesurer ce qu'un cache de caractéristiques coûte et rapporte, ou 03-4 si vous souhaitez examiner un pipeline multimodal complet. Chacun se lit indépendamment des autres.

## Lire les résultats de l'orchestration

Dans 03-2, le pipeline séquentiel fait passer une image par génération, transformation de style et agrandissement. Les sorties intermédiaires permettent de voir ce que chaque étape transmet à la suivante ; agrandir l'image n'assure pas à lui seul l'apparition de détails fidèles.

![Étapes de génération, de style et d'agrandissement d'une scène de montagne](assets/readme/img3-workflow1.webp)

Le parcours parallèle peut servir à comparer des sorties indépendantes. L'illustration ci-dessous montre **des graines différentes du même modèle Qwen**, et ne constitue donc pas une comparaison entre modèles. Dans le carnet, un sémaphore limite les générations GPU simultanées.

![Trois rendus Qwen obtenus avec des graines différentes](assets/readme/img3-workflow2.webp)

Le routage conditionnel relance une génération sous un seuil. Ici, le score est un indicateur simple fondé sur la luminance : il ne mesure ni fidélité au prompt ni qualité esthétique. Les tentatives ne s'améliorent pas nécessairement et peuvent toutes rester sous le seuil ; il faut prévoir une limite de relances et examiner les images.

![Scores de trois tentatives comparés à un seuil](assets/readme/img3-workflow3.png)

Les variantes de style ci-dessous illustrent l'intérêt de conserver plusieurs propositions pour une sélection humaine. Le carnet peut utiliser un substitut visuel lorsque ComfyUI est indisponible : vérifiez les messages et la provenance des sorties avant de les interpréter comme des générations réelles.

![Trois variantes stylistiques d'un chalet dans la neige](assets/readme/img3-workflow4.webp)

Dans 03-4, la comparaison avec et sans LoRA conserve le prompt généré et la graine, mais retire aussi les mots déclencheurs associés au LoRA. Elle aide à raisonner sur la contribution du style dans ce cas précis, sans établir une séparation parfaite et générale entre identité et style.

![Référence et rendus avec et sans LoRA dans le workflow de character design](assets/readme/img3-workflow5.webp)

La provenance des figures est décrite dans leur [manifest](assets/readme/MANIFEST.md).

## Cache de features : 03-5

Le carnet [03-5](Image-03-5-Cache-Features-LiteCa-Python.ipynb) applique LiteCa à une diffusion FLUX.1-schnell : il conserve les features intermédiaires entre deux pas de débruitage pour ne pas les recalculer. Cinq configurations sont rejouées dans les mêmes conditions — référence sans cache, cache résiduel par réutilisation, cache résiduel par prédiction de Taylor, puis cache LiteCa de rang 1 et de rang 2 — et le carnet en compare le temps, le volume du cache, le nombre de pas effectivement recalculés, le PSNR et l'écart moyen sur 8 bits.

Le résultat va contre l'intuition : le cache le plus simple est aussi le plus proche de la référence, et un cache plus riche n'achète aucun pas de calcul supplémentaire — il se paie en mémoire et en temps de génération. Le protocole (répétitions, pause thermique entre les exécutions) est donné avec les mesures, de sorte que le gain annoncé reste comparable d'une machine à l'autre. Le tableau de mesures et les images de référence sont dans [`assets/liteca/`](assets/liteca/).

L'état de la machine qui a produit ces chiffres — carte, versions des dépendances, licences, conditions d'accès au modèle — est affiché par le carnet lui-même (cellule d'import et section 7) ; le compte rendu daté de l'exécution de référence accompagne la PR qui a introduit le carnet.

## Approfondissements

- **Les deux axes du niveau** : [03-3](Image-03-3-Performance-Optimization-Python.ipynb) approfondit le coût (profiling, précision réduite, quantification, lots) et [03-4](Image-03-4-VLM-Character-Design-Workflow-Python.ipynb) approfondit le graphe (métadonnées PNG, prompt par VLM, LoRA) — chacun se lit seul après 03-1/03-2, et les deux se lisent indépendamment.
- **En amont, les modèles comparés** : les carnets [01-Foundation](../01-Foundation/README.md) et [02-Advanced](../02-Advanced/README.md) introduisent les moteurs (SDXL, FLUX, Qwen Image Edit) que ce niveau orchestre ; les paramètres de génération s'y lisent avec leurs chiffres.
- **En aval, les applications** : [04-Applications](../04-Applications/README.md) met en oeuvre ces pipelines sur des cas concrets (contenu pédagogique, workflows créatifs, intégration production).

## Pour aller plus loin

- Revenez au [sommaire Image](../README.md) pour situer ces techniques dans le parcours complet, puis appliquez-les dans les [applications](../04-Applications/README.md).
- Pour une comparaison utile, gardez trace des prompts, graines, résolutions, étapes, versions et conditions de chargement ; distinguez latence à froid et à chaud. Les métriques automatiques et l'évaluation humaine répondent à des questions différentes.
- Pour un pipeline reproductible, conservez le graphe et les paramètres, mais aussi les noms et versions des modèles et des nœuds. Les métadonnées d'une image peuvent être absentes ou supprimées lors d'une conversion.
