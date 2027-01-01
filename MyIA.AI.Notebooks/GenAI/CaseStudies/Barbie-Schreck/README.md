# Barbie-Schreck - Duel verbal multi-agents

[← CaseStudies](../README.md) | [↑ GenAI](../../README.md)

Ce cas d'usage fait tenir un débat entre deux agents : Barbie défend des positions optimistes avec élégance, l'Âne de Shrek riposte avec un humour absurde et décalé. Un style linguistique — rime, théâtre shakespearien, chanson — est tiré au sort au lancement et imposé aux deux agents par leurs instructions système. Chaque réplique de l'Âne est en outre illustrée par une image générée sur l'instance ComfyUI de la série.

Le carnet s'adresse à un lecteur déjà à l'aise en Python : il ne demande que les notions de base en Python et en algorithmique, et il suppose un service de conversation configuré ainsi que l'instance ComfyUI de la série, dont il consomme le workflow versionné.

## Comment lire ce README

Ce cas d'usage se lit à plusieurs vitesses, et le choix vous appartient.

- **Vous voulez voir le duel tourner** : exécutez le carnet en lecture suivie — chaque brique (contraintes, kernels, plugin d'images, agents, terminaison) s'ouvre sur sa lecture de résultat.
- **Vous voulez comprendre comment un plugin s'attache à un seul agent** : entrez par le plugin d'images, branché sur le kernel de l'Âne seulement — Barbie parle, l'Âne parle *et* illustre.
- **Vous cherchez un point précis** (terminaison sur contenu, agent arbitre, séparation entre texte et image) : chaque section est autonome et se referme sur le résultat qu'elle produit.

Le principe général — les vitesses de lecture et comment les reconnaître dans un README de série — est exposé dans [Choisir sa vitesse de lecture](../../../../README.md#choisir-sa-vitesse-de-lecture).

## Parcours principal

| # | Notebook | Ce qu'on y apprend | Public | Pour approfondir |
|---|----------|--------------------|--------|------------------|
| 1 | [CaseStudy-01-barbie-schreck-Python](CaseStudy-01-barbie-schreck-Python.ipynb) | Un débat multi-agents contraint : deux agents sur un kernel chacun, une contrainte de style tirée au sort et interpolée dans leurs instructions, un plugin d'images qui illustre les répliques de l'Âne via l'instance ComfyUI, et une stratégie de terminaison qui arrête le duel | Découverte | [Approfondissements](#approfondissements) |

## Approfondissements

### Compter les messages, pas seulement les répliques

La stratégie de base s’appuie sur la taille de l’historique. Dans une trace où chaque prise de parole ajoute une entrée, le message d’amorce et quatre répliques atteignent le seuil de cinq messages : le compteur ne signifie pas « cinq répliques d’agents ». Comparez la liste `repliques_du_duel`, alimentée par les réponses du groupe, à l’historique utilisé par la stratégie.

La variante de capitulation recherche des mots dans la dernière réplique. Comparez « je me rends » à « je refuse de dire : je me rends » : la présence de la chaîne ne suffit pas à reconnaître l’intention.

Aucun carnet de ce dossier ne porte de palier lettré : le parcours principal ci-dessus couvre tout ce qui s'exécute dans le dossier. Les approfondissements vivent dans le carnet lui-même, à ouvrir au moment où ils servent :

- les **exemples guidés** — ajouter des contraintes de style, créer un troisième agent (l'Arbitre), arrêter le débat sur une capitulation — donnent des variantes directement réutilisables ; chacun est suivi de la lecture de son résultat et de sa limite ;
- les **exercices non résolus** — rendre une contrainte vérifiable par le code et mesurer son taux de respect, faire entrer l'Arbitre dans le duel et lire ses notes, détecter une capitulation sans se tromper de cible — reprennent chacun une brique du duel ;
- le carnet jumeau [CaseStudy-01-barbie-schreck-Python_en](CaseStudy-01-barbie-schreck-Python_en.ipynb) en donne la version anglaise.

## Technologies

- **Semantic Kernel** : orchestration multi-agents (`ChatCompletionAgent`, `AgentGroupChat`, stratégie de terminaison)
- **ComfyUI (Qwen-Image 2.1)** : génération des illustrations de l'Âne, via le client partagé `shared/helpers/comfyui_client.py` et le workflow versionné de la série
- **Python** : orchestration du notebook

## Prérequis

```bash
pip install semantic-kernel python-dotenv ipython jupyter
```

Les clés sont lues dans le `.env` de la série `GenAI/` : l'endpoint du modèle de conversation et l'accès à l'instance ComfyUI. La mise en place de l'environnement et le diagnostic de l'instance sont décrits dans [00-GenAI-Environment](../../00-GenAI-Environment/README.md).

Si l'instance ComfyUI est injoignable, le plugin journalise l'erreur et rend la main : le débat se poursuit sans illustration. Le carnet perd alors sa dimension visuelle, mais rien ne s'arrête.

## Pour aller plus loin

- [SemanticKernel](../../SemanticKernel/README.md) : la série qui possède l'organe de l'orchestration d'agents — ce cas en est une application, pas le cours.
- [Fort-Boyard](../Fort-Boyard/README.md) : un second duel d'agents complet (sélection du locuteur, score, historique), sans génération d'images.
- [CaseStudies](../README.md) : les autres cas de la famille et leur provenance.

## Ressources

- [CaseStudy-01-barbie-schreck-Python_en](CaseStudy-01-barbie-schreck-Python_en.ipynb) : la version anglaise du carnet.
- Le catalogue du dépôt (`COURSE_CATALOG.generated.md`) est la source des décomptes — ce README présente le carnet, il ne le compte pas.

---

*Adapté d'une production étudiante EPF (Carole & Cléo) — voir [Généalogie et provenance](../README.md#généalogie-et-provenance).*
